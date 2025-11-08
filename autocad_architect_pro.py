"""
AutoCAD Architect Pro - v2.0
An intelligent, industrial-grade automation suite for AutoCAD Web.

This script refactors the original concept into a robust, class-based application
with enhanced image processing, a more professional user experience, and greater
control over the drawing process.

Key Enhancements in v2.0:
-   **Class-Based Architecture:** Encapsulates all logic within an `AutoCADArchitect`
    class, eliminating global state for improved stability and maintainability.
-   **Professional UX/UI:** Rich, clear console output for status, progress,
    and instructions, providing the feel of an industrial application.
-   **Advanced Image Pre-processing:**
    -   **Automatic Deskewing:** Automatically detects and corrects the rotation of
        input images to ensure lines are perfectly level.
    -   **Noise Reduction:** Applies image filtering to improve the accuracy of
        line detection.
-   **Smarter Drawing Logic:**
    -   **Spline Command Removed:** Exclusively uses `LINE` and `POLYLINE` for
        predictable and clean geometry.
    -   **Architectural Priority Sorting:** Continues to use the intelligent
        system to draw large foundational structures first.
-   **Enhanced User Control:**
    -   **Ortho (F8) & Snap (F7) Toggles:** Adds dedicated functions to toggle
        AutoCAD's Ortho and Snap modes during operation. The script will
        display their status.
"""

import os
import sys
import time
import random
import atexit
import shutil
import argparse
import webbrowser
import importlib.util
import re
import ctypes
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Tuple

# Third-party libraries (ensure installed: pip install pyautogui pynput pillow opencv-python)
import pyautogui as pag
from PIL import Image, ImageDraw, ImageTk
import tkinter as tk
from tkinter import filedialog

# Conditional imports for robustness
try:
    from pynput import keyboard
except ImportError:
    print("Warning: pynput not found. Hotkeys will be disabled. `pip install pynput`")
    keyboard = None

try:
    import cv2
    import numpy as np
    HAVE_OPENCV = True
except ImportError:
    print("Warning: opencv-python not found. Advanced image processing (deskew, analysis) will be disabled. `pip install opencv-python`")
    HAVE_OPENCV = False

# OpenAI is no longer used in this version
# try:
#     # Lazy OpenAI import: avoid static import errors by importing at runtime.
#     OpenAI = None
# except ImportError:
#     pass

# ============================================================================
# CONFIGURATION
# ============================================================================

class Config:
    """Static configuration class."""
    # AutoCAD Desktop is assumed to be open, so no URL is needed.
    # AUTOCAD_URL = "https://web.autocad.com/"
    
    # AI provider info is removed as we are focusing on static image tracing.
    # PROVIDER = "perplexity"
    # API_KEY = "..."
    # PERPLEXITY_IMAGE_MODEL = "sonar-pro"

    # Timing & Performance - Optimized for a balance of speed and human-like feel
    DELAY_COMMAND_CHAR = (0.005, 0.015)   # Time between typing characters in a command
    DELAY_COMMAND_CONFIRM = (0.05, 0.1) # Pause after hitting enter on a command
    DELAY_AFTER_CLICK = (0.005, 0.015)    # Pause after a mouse click
    DELAY_AFTER_KEY = (0.005, 0.01)      # Pause after a key press like 'enter' or 'esc'
    MOUSE_DURATION = (0.05, 0.15)         # Duration of mouse movement for a smoother glide
    EDGE_MARGIN = 50

    # Batch Strategy
    BATCH_SIZE = 200
    MIN_BATCH_DELAY = 1.5
    
    # Grid-based sectional drawing
    GRID_ROWS = 3
    GRID_COLS = 3
    SECTION_OVERLAP = 10  # Pixels of overlap between sections to avoid gaps

    # Paths
    SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
    SCREENSHOT_DIR = os.path.join(SCRIPT_DIR, "autocad_screenshots")
    TARGET_IMAGES_DIR = os.path.join(SCRIPT_DIR, "target_images")
    LOG_FILE = os.path.join(SCRIPT_DIR, "architect_pro.log")

    # Image Processing
    IMAGE_SIZE = (800, 600)
    DESKEW_THRESHOLD = 0.5  # Angle in degrees to trigger deskew
    LINE_DETECTION_THRESHOLD = 50
    COLLINEARITY_THRESHOLD_SQ = 25 # Threshold for determining if a polyline is straight
    MIN_LINE_LENGTH_FOR_POLYLINE = 20 # Lines shorter than this will be single lines if possible
    
    # Contour Simplification - Higher values = fewer points = faster but less accurate
    CONTOUR_EPSILON_FACTOR = 0.0005  # Multiplied by contour perimeter for Douglas-Peucker (lower = more precise)
    MIN_ANGLE_CHANGE_DEGREES = 1.0  # Minimum angle change to keep a point (degrees) (lower = more precise)
    MAX_SEGMENT_LENGTH = 25  # Maximum distance between points before adding intermediate point (pixels)

    # AutoCAD Commands & Keys
    COMMANDS = {
        "L": "Line", "C": "Circle", "REC": "Rectangle", "PL": "Polyline",
        "A": "Arc", "EL": "Ellipse", "H": "Hatch", "M": "Move", "CO": "Copy",
        "TR": "Trim", "O": "Offset", "E": "Erase", "Z": "Zoom", "P": "Pan"
    }
    KEYS = ["enter", "space", "tab", "esc", "f7", "f8"]


# ============================================================================
# UI COMPONENTS
# ============================================================================

def prompt_for_image_file() -> Optional[str]:
    """Opens a GUI dialog to select an image file."""
    root = tk.Tk()
    root.withdraw()  # Hide the main window
    
    # Ask for the file
    filepath = filedialog.askopenfilename(
        title="Select a Floor Plan Image to Trace",
        filetypes=[("Image Files", "*.png *.jpg *.jpeg *.bmp"), ("All files", "*.*")]
    )
    
    root.destroy()
    return filepath if filepath else None

# ============================================================================
# UTILITY & HELPER FUNCTIONS
# ============================================================================

def print_header(title: str):
    """Prints a formatted header to the console."""
    print("\n" + "=" * 80)
    print(f"    {title.upper()}")
    print("=" * 80)

def print_status(key: str, value: str, indent=2):
    """Prints a formatted status line."""
    print(f"{' ' * indent}• {key:<25}: {value}")

def log_message(message: str):
    """Logs a message to the console and a file."""
    print(message)
    with open(Config.LOG_FILE, "a") as f:
        f.write(f"[{time.strftime('%Y-%m-%d %H:%M:%S')}] {message}\n")

# ============================================================================
# THE CORE APPLICATION CLASS
# ============================================================================

class AutoCADArchitect:
    """
    The main controller for the AutoCAD automation process.
    Manages state, UI, and all interactions with AutoCAD.
    """
    
    # Windows constants for preventing sleep
    ES_CONTINUOUS = 0x80000000
    ES_SYSTEM_REQUIRED = 0x00000001
    ES_DISPLAY_REQUIRED = 0x00000002

    def __init__(self, image_path: Optional[str]):
        # Core state
        self.static_image_path = image_path
        self.stop_event = False
        self.pause_event = True  # Start paused, waiting for F1

        # Workspace & Image Scaling
        self.workspace_center: Optional[Tuple[int, int]] = None
        self.workspace_dims: Optional[Tuple[int, int]] = None
        self.image_dims: Optional[Tuple[int, int]] = None
        self.pixels_per_mm = 1.0  # Default scale

        # AutoCAD state toggles
        self.is_ortho_on = False
        self.is_snap_on = False
        self.is_polar_on = False
        self.is_osnap_on = False

        # Drawing state
        self.drawn_mask: Optional[np.ndarray] = None
        self.batch_count = 0
        self.total_steps_executed = 0
        self.current_target_lines: Optional[List] = None
        self.current_target_offset = 0
        
        # Grid-based sectional drawing
        self.grid_sections: Optional[List[Dict]] = None
        self.current_section_index = 0
        self.current_section_bounds: Optional[Tuple[int, int, int, int]] = None

        # Initialize environment
        self._setup()

    def _prevent_sleep(self):
        """Prevents Windows from going to sleep or turning off the display."""
        try:
            ctypes.windll.kernel32.SetThreadExecutionState(
                self.ES_CONTINUOUS | self.ES_SYSTEM_REQUIRED | self.ES_DISPLAY_REQUIRED
            )
            log_message("Sleep prevention activated - PC will stay awake during script execution.")
        except Exception as e:
            log_message(f"Warning: Could not prevent sleep mode: {e}")

    def _allow_sleep(self):
        """Allows Windows to resume normal sleep/display settings."""
        try:
            ctypes.windll.kernel32.SetThreadExecutionState(self.ES_CONTINUOUS)
            log_message("Sleep prevention deactivated - PC can sleep normally.")
        except Exception as e:
            log_message(f"Warning: Could not restore sleep settings: {e}")

    def _setup(self):
        """Initial setup: clear cache, setup hotkeys, and print banner."""
        pag.FAILSAFE = False
        pag.PAUSE = 0.0
        self._cleanup_cache()
        atexit.register(self._cleanup_cache)
        atexit.register(self._allow_sleep)  # Restore sleep settings on exit
        
        # Prevent computer from sleeping during execution
        self._prevent_sleep()

        if keyboard:
            listener = keyboard.Listener(on_press=self._on_key)
            listener.start()

        self._print_crazy_banner()
        print_header("AutoCAD Architect Pro v2.0")
        log_message("System initialized.")

    def _cleanup_cache(self):
        """Removes temporary files and directories."""
        for path in [Config.SCREENSHOT_DIR, Config.TARGET_IMAGES_DIR]:
            if os.path.isdir(path):
                try:
                    shutil.rmtree(path)
                    log_message(f"Cleared cache directory: {path}")
                except Exception as e:
                    log_message(f"Error clearing cache {path}: {e}")
        # Reset in-memory state
        self.current_target_lines = None
        self.current_target_offset = 0
        self.grid_sections = None
        self.current_section_index = 0
        self.current_section_bounds = None

    def _on_key(self, key):
        """Handles global hotkey presses."""
        try:
            if key == keyboard.Key.f2:
                log_message("F2 pressed: Stop signal received.")
                self.stop_event = True
            elif key == keyboard.Key.f1:
                # If workspace is not set, F1 is for calibration.
                if not self._workspace_ready():
                    if self.workspace_center is None:
                        self.workspace_center = pag.position()
                        log_message(f"F1 pressed: Workspace center calibrated at {self.workspace_center}")
                else: # Otherwise, it's for pause/resume.
                    self.pause_event = not self.pause_event
                    log_message("F1 pressed: Script " + ("paused." if self.pause_event else "resumed."))
            elif key == keyboard.Key.f8:
                self.toggle_ortho()
            elif key == keyboard.Key.f7:
                self.toggle_snap()
            elif key == keyboard.Key.f3:
                self.toggle_osnap()
            elif key == keyboard.Key.f10:
                self.toggle_polar()
        except Exception as e:
            log_message(f"Error in hotkey handler: {e}")

    def _workspace_ready(self) -> bool:
        """Checks if the workspace has been calibrated."""
        return self.workspace_center is not None and self.workspace_dims is not None

    def _print_crazy_banner(self):
        """Prints the glorious ASCII art banner."""
        banner = (
            "  @@@@   @@@@  @@@@  @@@@  @@@@  @@@@  @@@@  @@@@  @@@@  @@@@  @@@@  @@@@  @@@@\n"
            " @@  @@ @@  @@ @@  @@ @@  @@ @@  @@ @@  @@ @@  @@ @@  @@ @@  @@ @@  @@ @@  @@\n"
            "@@      @@      @@      @@      @@      @@      @@      @@      @@      @@   \n"
            "@@  @@@ @@  @@@ @@  @@@ @@  @@@ @@  @@@ @@  @@@ @@  @@@ @@  @@@ @@  @@@ @@  \n"
            " @@  @@ @@  @@ @@  @@ @@  @@ @@  @@ @@  @@ @@  @@ @@  @@ @@  @@ @@  @@ @@  @@\n"
            "  @@@@   @@@@  @@@@  @@@@  @@@@  @@@@  @@@@  @@@@  @@@@  @@@@  @@@@  @@@@  @@@@\n"
            "\n"
            "  ######   ##     ## ######## ########  ##       ##  ######  ##     ## ##\n"
            " ##    ##  ##     ##    ##    ##     ## ##       ## ##    ## ##     ## ##\n"
            " ##        ##     ##    ##    ##     ## ##       ## ##       ##     ## ##\n"
            " ##   #### ##     ##    ##    ########  ##       ## ##       ######### ##\n"
            " ##    ##  ##     ##    ##    ##   ##   ##       ## ##       ##     ## ##\n"
            " ##    ##  ##     ##    ##    ##    ##  ##       ## ##    ## ##     ## ##\n"
            "  ######    #######     ##    ##     ## ########  ##  ######  ##     ## ########\n"
            "\n"
            "  $$$$$$  $$$$$$  $$$$$$  $$$$$$  $$$$$$  $$$$$$  $$$$$$  $$$$$$  $$$$$$  $$$$$$\n"
            " $$      $$      $$      $$      $$      $$      $$      $$      $$      $$      \n"
            " $$  $$$ $$  $$$ $$  $$$ $$  $$$ $$  $$$ $$  $$$ $$  $$$ $$  $$$ $$  $$$ $$  $$$\n"
            " $$   $$ $$   $$ $$   $$ $$   $$ $$   $$ $$   $$ $$   $$ $$   $$ $$   $$ $$   $$\n"
            "  $$$$$$   $$$$$$  $$$$$$  $$$$$$  $$$$$$  $$$$$$  $$$$$$  $$$$$$  $$$$$$  $$$$$$\n"
            "\n"
            "   AUTOCLIKS by PRI - ARCHITECT PRO v2.0\n"
        )
        print(banner)

    def run(self):
        """The main execution loop."""
        print_status("Mode", "Static Image Tracing")
        print_status("Input", self.static_image_path)
        print("-" * 80)

        # self._open_autocad() # Removed for desktop usage
        self._calibrate_workspace()

        if self.stop_event:
            log_message("Calibration cancelled. Exiting.")
            return

        if self.workspace_center:
            log_message("Clicking center to focus AutoCAD window.")
            pag.click(self.workspace_center[0], self.workspace_center[1])

        log_message("Starting automation loop in 5 seconds...")
        time.sleep(5)

        while not self.stop_event:
            steps = self._get_next_batch()

            if not steps:
                log_message("No more steps to execute. Process finished.")
                break

            executed_count = self._execute_batch(steps)
            if executed_count == 0 and not self.stop_event:
                log_message("Batch failed to execute any steps. Retrying...")
                time.sleep(Config.MIN_BATCH_DELAY)

        print_header("Automation Complete")
        self._allow_sleep()  # Allow sleep when done

    def _open_autocad(self):
        """DEPRECATED: This is no longer needed for AutoCAD Desktop."""
        log_message("Assuming AutoCAD Desktop is open and active.")
        pass

    def _calibrate_workspace(self):
        """Guides the user through the new F1-based workspace calibration."""
        print_header("Workspace Calibration")
        print_status("Action", "Move your mouse to the desired CENTER of your drawing area.")
        print_status("Keystroke", "Press F1 to set the center point and begin.")
        print_status("Hotkeys", "F1: Pause/Resume (after start) | F2: Stop Script")
        print_status("Toggles", "F3: Osnap | F7: Snap | F8: Ortho | F10: Polar")
        print("-" * 80)

        while self.workspace_center is None and not self.stop_event:
            time.sleep(0.1)

        if self.workspace_center:
            log_message(f"Workspace center calibrated at: {self.workspace_center}")
            # Automatically define a default workspace dimension, can be refined
            screen_w, screen_h = pag.size()
            self.workspace_dims = (screen_w * 0.8, screen_h * 0.8)
            log_message(f"Initial workspace dimensions set to: {self.workspace_dims}")

    def _get_next_batch(self) -> List[Dict]:
        """Gets the next batch of drawing steps from the image using grid-based sectional drawing."""
        
        # If this is the first run, process the image and create grid sections
        if self.current_target_lines is None:
            log_message(f"Processing static image: {self.static_image_path}")
            
            processed_image_path, self.image_dims = self._process_image(self.static_image_path)
            if not processed_image_path:
                log_message("FATAL: Image processing failed. Cannot extract lines.")
                self.stop_event = True
                return []
            
            # Initialize the drawn mask with the same dimensions as the image
            self.drawn_mask = np.zeros((self.image_dims[1], self.image_dims[0]), dtype=np.uint8)
                
            self.current_target_lines = self._extract_lines_from_image(processed_image_path)
            if not self.current_target_lines:
                log_message("FATAL: No lines were detected in the image.")
                self.stop_event = True
                return []

            log_message(f"Detected and sorted {len(self.current_target_lines)} shapes by architectural priority.")
            
            # Create grid sections
            self.grid_sections = self._create_grid_sections(self.image_dims[0], self.image_dims[1])
            self.current_section_index = 0
            self.current_target_offset = 0
            
            # Don't set scale here - it will be set per-section in _navigate_to_section
            log_message(f"Grid-based sectional drawing initialized - each section will fill workspace")
        
        # Process sections sequentially
        while self.current_section_index < len(self.grid_sections):
            current_section = self.grid_sections[self.current_section_index]
            
            # Navigate to this section if we just started it
            if self.current_target_offset == 0:
                self.current_section_bounds = current_section['bounds']
                self._navigate_to_section(current_section)
                log_message(f"Processing section {self.current_section_index + 1}/{len(self.grid_sections)}")
            
            # Get ALL lines that belong to this section (not just a batch)
            section_lines = []
            for line in self.current_target_lines:
                if self._is_line_in_section(line, self.current_section_bounds):
                    # Only include if not already drawn
                    if not self._is_line_drawn(line):
                        section_lines.append(line)
            
            # Build steps for lines in this section
            if section_lines:
                # Build a batch of steps
                steps, used = self._build_steps_from_lines_batch(section_lines, Config.BATCH_SIZE)
                
                if steps:
                    return steps
            
            # This section is complete, move to next
            log_message(f"Section {self.current_section_index + 1}/{len(self.grid_sections)} complete - {len(section_lines)} lines processed")
            self.current_section_index += 1
            self.current_target_offset = 0  # Reset for next section
        
        # All sections processed
        log_message("All grid sections processed!")
        return []

    def _execute_command(self, name: str):
        """Executes an AutoCAD command shortcut."""
        name = str(name).strip().upper()
        if not name or name not in Config.COMMANDS:
            log_message(f"Invalid command: '{name}'")
            return False
        
        log_message(f"Command: {name} ({Config.COMMANDS[name]})")
        
        # Press ESC to cancel any active tool
        pag.press("esc")
        time.sleep(0.1)
        
        for char in name.lower():
            pag.press(char)
            time.sleep(random.uniform(*Config.DELAY_COMMAND_CHAR))
        
        pag.press("enter")
        time.sleep(random.uniform(*Config.DELAY_COMMAND_CONFIRM))
        return True

    def _execute_key(self, key: str):
        """Presses a special key."""
        key = str(key).strip().lower()
        if key not in Config.KEYS:
            log_message(f"Invalid key: '{key}'")
            return False
        
        pag.press(key)
        time.sleep(random.uniform(*Config.DELAY_AFTER_KEY))
        return True

    def _execute_move(self, mode: str, params: Dict):
        """Moves the mouse with precision and human-like motion."""
        if not self._workspace_ready(): return False

        # For autonomous mode, all moves are absolute based on calculation
        x, y = int(params.get("x", 0)), int(params.get("y", 0))

        try:
            # Use easeInOutQuad for smooth, human-like acceleration and deceleration
            pag.moveTo(x, y, duration=random.uniform(*Config.MOUSE_DURATION), tween=pag.easeInOutQuad)
            time.sleep(0.01)
            
            # Precision correction: ensure exact position
            actual_x, actual_y = pag.position()
            if abs(actual_x - x) > 1 or abs(actual_y - y) > 1:
                # Direct move to exact position
                pag.moveTo(x, y, duration=0.02)
                time.sleep(0.01)
            
            return True
        except Exception as e:
            log_message(f"Mouse move failed: {e}")
            return False

    def _execute_click(self):
        """Executes a click at the current mouse position."""
        if not self._workspace_ready(): return False
        
        time.sleep(random.uniform(0.01, 0.03)) # Pre-click settle
        pag.click()
        time.sleep(random.uniform(*Config.DELAY_AFTER_CLICK))
        return True

    def _execute_batch(self, steps: List[Dict]) -> int:
        """Executes a list of drawing steps."""
        self.batch_count += 1
        total_in_batch = len(steps)
        executed_count = 0

        print_header(f"Executing Batch #{self.batch_count} ({total_in_batch} steps)")

        for i, step in enumerate(steps, 1):
            if self.stop_event:
                log_message("Stop event received, aborting batch.")
                break
            while self.pause_event:
                time.sleep(0.1)

            progress = f"[{i}/{total_in_batch}] ({(i / total_in_batch) * 100:.1f}%)"
            action = step.get("a", "")
            success = False
            
            if action == "cmd":
                success = self._execute_command(step.get("n"))
            elif action == "key":
                success = self._execute_key(step.get("k"))
            elif action == "mov":
                success = self._execute_move(step.get("m"), step)
            elif action == "clk":
                success = self._execute_click()
            
            if success:
                executed_count += 1
            else:
                log_message(f"Step failed: {step}. Skipping rest of batch.")
                break

        log_message(f"Batch #{self.batch_count} complete. Executed {executed_count}/{total_in_batch} steps.")
        self._capture_screenshot()
        return executed_count

    def _is_mostly_linear(self, pts: List[Tuple[int, int]]) -> bool:
        """Checks if a series of points are roughly collinear."""
        if len(pts) < 3:
            return True
        (x0, y0), (x1, y1) = pts[0], pts[-1]
        dx, dy = x1 - x0, y1 - y0
        length_sq = dx*dx + dy*dy
        if length_sq == 0: return True # All points are the same

        max_dev_sq = 0.0
        for (x, y) in pts[1:-1]:
            # Calculate distance squared from point to the line segment
            cross_product = (x - x0) * dy - (y - y0) * dx
            dist_sq = (cross_product * cross_product) / length_sq
            if dist_sq > max_dev_sq:
                max_dev_sq = dist_sq
        
        return max_dev_sq < Config.COLLINEARITY_THRESHOLD_SQ

    def _simplify_contour_by_angle(self, points: List[Tuple[int, int]]) -> List[Tuple[int, int]]:
        """
        Intelligently reduces points by removing those where angle doesn't change significantly.
        Always keeps first and last points.
        """
        if len(points) <= 2:
            return points
        
        simplified = [points[0]]  # Always keep first point
        
        for i in range(1, len(points) - 1):
            p_prev = simplified[-1]
            p_curr = points[i]
            p_next = points[i + 1]
            
            # Calculate vectors
            v1_x, v1_y = p_curr[0] - p_prev[0], p_curr[1] - p_prev[1]
            v2_x, v2_y = p_next[0] - p_curr[0], p_next[1] - p_curr[1]
            
            # Skip if either vector is too short (nearly same point)
            len1_sq = v1_x * v1_x + v1_y * v1_y
            len2_sq = v2_x * v2_x + v2_y * v2_y
            if len1_sq < 4 or len2_sq < 4:  # Less than 2 pixels
                continue
            
            # Calculate angle between vectors using dot product
            dot_product = v1_x * v2_x + v1_y * v2_y
            len1 = len1_sq ** 0.5
            len2 = len2_sq ** 0.5
            
            # cos(angle) = dot / (len1 * len2)
            cos_angle = dot_product / (len1 * len2)
            cos_angle = max(-1.0, min(1.0, cos_angle))  # Clamp to [-1, 1]
            
            # Calculate angle in degrees
            angle_rad = np.arccos(cos_angle)
            angle_deg = np.degrees(angle_rad)
            
            # Keep point if angle change is significant
            if angle_deg >= Config.MIN_ANGLE_CHANGE_DEGREES:
                simplified.append(p_curr)
        
        simplified.append(points[-1])  # Always keep last point
        
        return simplified

    def _ensure_segment_density(self, points: List[Tuple[int, int]]) -> List[Tuple[int, int]]:
        """
        Ensures no segment is too long by adding intermediate points where needed.
        This improves precision on curves while keeping straight lines efficient.
        """
        if len(points) < 2:
            return points
        
        result = [points[0]]
        
        for i in range(len(points) - 1):
            p1 = points[i]
            p2 = points[i + 1]
            
            # Calculate distance between points
            dx = p2[0] - p1[0]
            dy = p2[1] - p1[1]
            distance = (dx * dx + dy * dy) ** 0.5
            
            # If segment is too long, add intermediate points
            if distance > Config.MAX_SEGMENT_LENGTH:
                # Calculate how many subdivisions we need
                num_subdivisions = int(np.ceil(distance / Config.MAX_SEGMENT_LENGTH))
                
                # Add intermediate points
                for j in range(1, num_subdivisions):
                    t = j / num_subdivisions
                    intermediate_x = int(p1[0] + dx * t)
                    intermediate_y = int(p1[1] + dy * t)
                    result.append((intermediate_x, intermediate_y))
            
            result.append(p2)
        
        return result

    def _create_grid_sections(self, img_width: int, img_height: int) -> List[Dict]:
        """
        Divides the image into a grid of sections for sequential drawing.
        Returns a list of section dictionaries with bounds and center points.
        """
        sections = []
        section_width = img_width / Config.GRID_COLS
        section_height = img_height / Config.GRID_ROWS
        
        for row in range(Config.GRID_ROWS):
            for col in range(Config.GRID_COLS):
                # Calculate bounds with overlap
                x_start = max(0, int(col * section_width - Config.SECTION_OVERLAP))
                y_start = max(0, int(row * section_height - Config.SECTION_OVERLAP))
                x_end = min(img_width, int((col + 1) * section_width + Config.SECTION_OVERLAP))
                y_end = min(img_height, int((row + 1) * section_height + Config.SECTION_OVERLAP))
                
                # Center of the section in image coordinates
                center_x = (x_start + x_end) // 2
                center_y = (y_start + y_end) // 2
                
                section = {
                    'index': len(sections),
                    'row': row,
                    'col': col,
                    'bounds': (x_start, y_start, x_end, y_end),
                    'center': (center_x, center_y),
                    'width': x_end - x_start,
                    'height': y_end - y_start
                }
                sections.append(section)
        
        log_message(f"Created {len(sections)} grid sections ({Config.GRID_ROWS}x{Config.GRID_COLS})")
        return sections

    def _is_line_in_section(self, line_points: List[Tuple[int, int]], section_bounds: Tuple[int, int, int, int]) -> bool:
        """
        Checks if a line has any points within a section's bounds.
        """
        x_start, y_start, x_end, y_end = section_bounds
        
        for x, y in line_points:
            if x_start <= x <= x_end and y_start <= y <= y_end:
                return True
        return False

    def _navigate_to_section(self, section: Dict):
        """
        Pans the canvas to center on a specific grid section and updates the scale
        so that this section fills the workspace.
        """
        section_center_img = section['center']
        
        log_message(f"Navigating to section {section['index']+1}/{len(self.grid_sections)} (Row {section['row']+1}, Col {section['col']+1})")
        
        # Calculate scale for this section to fill ~80% of the workspace
        if self.workspace_dims:
            scale_x = section['width'] / (self.workspace_dims[0] * 0.8)
            scale_y = section['height'] / (self.workspace_dims[1] * 0.8)
            self.pixels_per_mm = max(scale_x, scale_y)
            log_message(f"Section scale adjusted: 1mm = {self.pixels_per_mm:.2f} pixels (zoomed in {Config.GRID_ROWS}x)")
        
        # Map the section center to screen coordinates with the NEW scale
        target_screen_point = self._map_point_to_screen(section_center_img)
        
        # Get screen center
        screen_center_x, screen_center_y = pag.size()[0] // 2, pag.size()[1] // 2
        
        # Calculate how much we need to pan to center this section
        dx = screen_center_x - target_screen_point[0]
        dy = screen_center_y - target_screen_point[1]
        
        # Pan to center the section
        if abs(dx) > 20 or abs(dy) > 20:
            log_message(f"Panning canvas by ({dx}, {dy}) to center section...")
            pag.mouseDown(button='middle')
            time.sleep(0.1)
            pag.moveRel(dx, dy, duration=0.5, tween=pag.easeInOutQuad)
            time.sleep(0.1)
            pag.mouseUp(button='middle')
            
            # Update workspace center after pan
            if self.workspace_center:
                self.workspace_center = (
                    self.workspace_center[0] + dx,
                    self.workspace_center[1] + dy
                )
            
            time.sleep(0.4)  # Let the canvas settle
        
        log_message(f"Section {section['index']+1} ready - drawing area centered and scaled")

    def _build_steps_from_lines(self, lines: List[List[Tuple[int, int]]]) -> Tuple[List[Dict], int]:
        """
        Converts detected lines into AutoCAD steps, preventing duplicates.
        Uses only LINE and POLYLINE.
        """
        steps: List[Dict] = []
        lines_processed_count = 0
        
        for line_points in lines:
            lines_processed_count += 1
            if len(line_points) < 2:
                continue

            # Check if this line has already been substantially drawn
            if self._is_line_drawn(line_points):
                continue

            # Ensure left-to-right drawing for consistency
            if line_points[0][0] > line_points[-1][0]:
                line_points.reverse()

            # Use LINE for 2-point segments, POLYLINE for everything else
            is_simple_line = len(line_points) == 2
            
            # Generate steps for the points
            points_to_draw = [line_points[0], line_points[-1]] if is_simple_line else line_points
            
            # Start the appropriate command
            steps.append({"a": "cmd", "n": "L" if is_simple_line else "PL"})

            for point in points_to_draw:
                # Map point to screen coordinates
                screen_point = self._map_point_to_screen(point)
                steps.append({"a": "mov", "m": "abs", "x": screen_point[0], "y": screen_point[1]})
                steps.append({"a": "clk"})
            
            steps.append({"a": "key", "k": "enter"}) # End the command

            # Mark this line as drawn to prevent duplicates
            self._mark_line_as_drawn(line_points)
            
            # Stop adding steps if the batch is getting too large
            if len(steps) > Config.BATCH_SIZE:
                break
        
        return steps, lines_processed_count

    def _build_steps_from_lines_batch(self, lines: List[List[Tuple[int, int]]], max_steps: int) -> Tuple[List[Dict], int]:
        """
        Builds a batch of steps from lines, respecting the max_steps limit.
        """
        steps: List[Dict] = []
        lines_processed_count = 0
        
        for line_points in lines:
            if len(line_points) < 2:
                continue

            # Check if already drawn
            if self._is_line_drawn(line_points):
                continue

            # Ensure left-to-right drawing
            if line_points[0][0] > line_points[-1][0]:
                line_points.reverse()

            # Use LINE for 2-point segments, POLYLINE for everything else
            is_simple_line = len(line_points) == 2
            points_to_draw = [line_points[0], line_points[-1]] if is_simple_line else line_points
            
            # Start the appropriate command
            steps.append({"a": "cmd", "n": "L" if is_simple_line else "PL"})

            for point in points_to_draw:
                screen_point = self._map_point_to_screen(point)
                steps.append({"a": "mov", "m": "abs", "x": screen_point[0], "y": screen_point[1]})
                steps.append({"a": "clk"})
            
            steps.append({"a": "key", "k": "enter"})

            # Mark as drawn
            self._mark_line_as_drawn(line_points)
            lines_processed_count += 1
            
            # Check if we've hit the batch limit
            if len(steps) >= max_steps:
                break
        
        return steps, lines_processed_count

    def _is_point_in_view(self, screen_point: Tuple[int, int]) -> bool:
        """Checks if a screen point is within the visible workspace."""
        if not self.workspace_dims: return False
        sx, sy = screen_point
        cx, cy = pag.size()[0] // 2, pag.size()[1] // 2 # Assume current view is centered
        w, h = self.workspace_dims
        
        return (cx - w/2 + Config.EDGE_MARGIN < sx < cx + w/2 - Config.EDGE_MARGIN and
                cy - h/2 + Config.EDGE_MARGIN < sy < cy + h/2 - Config.EDGE_MARGIN)

    def _pan_to_point(self, target_screen_point: Tuple[int, int]) -> List[Dict]:
        """
        Generates steps to pan the AutoCAD canvas to bring a target point into view.
        This simulates holding the middle mouse button and dragging.
        """
        log_message(f"Target point {target_screen_point} is off-screen. Panning canvas.")
        
        screen_center_x, screen_center_y = pag.size()[0] // 2, pag.size()[1] // 2
        
        # Calculate vector from where the point is to where we want it (the center)
        drag_vector_x = screen_center_x - target_screen_point[0]
        drag_vector_y = screen_center_y - target_screen_point[1]

        # The drag starts from the current mouse position, let's move it to the target first
        start_drag_pos_x, start_drag_pos_y = target_screen_point
        
        # The end position for the drag operation
        end_drag_pos_x = start_drag_pos_x + drag_vector_x
        end_drag_pos_y = start_drag_pos_y + drag_vector_y

        steps = [
            # Move to the point we want to drag
            {"a": "mov", "m": "abs", "x": start_drag_pos_x, "y": start_drag_pos_y},
        ]

        # Simulate middle-mouse-button drag
        pag.mouseDown(button='middle')
        time.sleep(0.1)
        pag.moveTo(end_drag_pos_x, end_drag_pos_y, duration=0.5, tween=pag.easeInOutQuad)
        time.sleep(0.1)
        pag.mouseUp(button='middle')
        
        # Update our internal model of where the workspace center is now
        if self.workspace_center:
            self.workspace_center = (
                self.workspace_center[0] - drag_vector_x,
                self.workspace_center[1] - drag_vector_y
            )
            log_message(f"Internal workspace center updated to {self.workspace_center} after pan.")

        return steps

    def _is_line_drawn(self, line_points: List[Tuple[int, int]]) -> bool:
        """Checks the drawn_mask to see if a line has already been drawn."""
        if self.drawn_mask is None or len(line_points) < 2:
            return False
        
        # Check a few sample points along the line
        mid_point_idx = len(line_points) // 2
        p1 = line_points[0]
        p_mid = line_points[mid_point_idx]
        p2 = line_points[-1]

        # If the start, middle, and end points are all on a drawn area, assume it's drawn
        if (self.drawn_mask[p1[1], p1[0]] > 0 and
            self.drawn_mask[p_mid[1], p_mid[0]] > 0 and
            self.drawn_mask[p2[1], p2[0]] > 0):
            return True
            
        return False

    def _mark_line_as_drawn(self, line_points: List[Tuple[int, int]]):
        """Marks a line as drawn on the internal mask."""
        if self.drawn_mask is None:
            return
        
        # Convert points to a numpy array for OpenCV
        pts = np.array(line_points, dtype=np.int32).reshape((-1, 1, 2))
        # Draw the polyline on the mask. Thickness > 1 helps cover near-misses.
        cv2.polylines(self.drawn_mask, [pts], isClosed=False, color=255, thickness=3)

    def _clamp_point(self, x: int, y: int) -> Tuple[int, int]:
        """Clamps a point to the workspace boundaries."""
        if not self.workspace_center or not self.workspace_dims:
            # Fallback to screen boundaries
            sw, sh = pag.size()
            return (max(0, min(x, sw - 1)), max(0, min(y, sh - 1)))
        
        # Clamp to workspace dimensions
        cx, cy = self.workspace_center
        w, h = self.workspace_dims
        
        min_x = int(cx - w / 2 + Config.EDGE_MARGIN)
        max_x = int(cx + w / 2 - Config.EDGE_MARGIN)
        min_y = int(cy - h / 2 + Config.EDGE_MARGIN)
        max_y = int(cy + h / 2 - Config.EDGE_MARGIN)
        
        clamped_x = max(min_x, min(x, max_x))
        clamped_y = max(min_y, min(y, max_y))
        
        return (clamped_x, clamped_y)

    def _map_point_to_screen(self, img_point: Tuple[int, int]) -> Tuple[int, int]:
        """Maps a point from image coordinates to absolute screen coordinates with high precision."""
        if not self._workspace_ready() or not self.image_dims: return (0, 0)
        
        img_x, img_y = img_point
        
        # If we're in sectional mode, map relative to current section center
        if self.current_section_bounds:
            x_start, y_start, x_end, y_end = self.current_section_bounds
            section_center_x = (x_start + x_end) / 2.0
            section_center_y = (y_start + y_end) / 2.0
            
            # Calculate offset from section center (using float for precision)
            dx_from_section_center = float(img_x) - section_center_x
            dy_from_section_center = float(img_y) - section_center_y
            
            # Scale to screen coordinates with sub-pixel precision
            screen_dx = dx_from_section_center / self.pixels_per_mm
            screen_dy = dy_from_section_center / self.pixels_per_mm
            
            # Map to workspace center and round to nearest pixel
            work_x = int(round(self.workspace_center[0] + screen_dx))
            work_y = int(round(self.workspace_center[1] + screen_dy))
        else:
            # Fallback to original mapping for full image
            img_w, img_h = self.image_dims
            
            # Center the image coordinate system around (0,0) with float precision
            img_x_centered = float(img_x) - (img_w / 2.0)
            img_y_centered = float(img_y) - (img_h / 2.0)
            
            # Apply scale
            screen_dx = img_x_centered / self.pixels_per_mm
            screen_dy = img_y_centered / self.pixels_per_mm
            
            # Calculate absolute screen coordinates and round
            work_x = int(round(self.workspace_center[0] + screen_dx))
            work_y = int(round(self.workspace_center[1] + screen_dy))
        
        return self._clamp_point(work_x, work_y)

    def _process_image(self, image_path: str) -> Tuple[Optional[str], Optional[Tuple[int, int]]]:
        """Deskews, cleans, and returns the path and dimensions of the processed image."""
        if not HAVE_OPENCV:
            log_message("OpenCV not found. Skipping image processing.")
            try:
                with Image.open(image_path) as img:
                    return image_path, img.size
            except Exception as e:
                log_message(f"Failed to get image size with PIL: {e}")
                return None, None
        
        try:
            log_message(f"Processing image: {image_path}")
            img = cv2.imread(image_path, cv2.IMREAD_GRAYSCALE)
            if img is None:
                log_message("Failed to load image for processing.")
                return None, None

            h, w = img.shape
            dims = (w, h)

            # 1. Deskew
            angle = self._get_skew_angle(img)
            if abs(angle) > Config.DESKEW_THRESHOLD:
                log_message(f"Image is skewed by {angle:.2f} degrees. Correcting...")
                img = self._rotate_image(img, angle)
            else:
                log_message("Image orientation is acceptable. No deskew needed.")

            # 2. Noise Reduction
            img = cv2.medianBlur(img, 3)

            # Save the processed image
            os.makedirs(Config.TARGET_IMAGES_DIR, exist_ok=True)
            processed_path = os.path.join(Config.TARGET_IMAGES_DIR, "processed_image.png")
            cv2.imwrite(processed_path, img)
            log_message(f"Processed image saved to: {processed_path}")
            return processed_path, dims

        except Exception as e:
            log_message(f"Error during image processing: {e}")
            return None, None

    def _get_skew_angle(self, img: np.ndarray) -> float:
        """Calculates the skew angle of the image using Hough Line Transform."""
        # Invert image (lines are white on black) and find edges
        img_inv = cv2.bitwise_not(img)
        edges = cv2.Canny(img_inv, 50, 150, apertureSize=3)
        
        lines = cv2.HoughLinesP(edges, 1, np.pi / 180, threshold=100, minLineLength=100, maxLineGap=10)
        if lines is None:
            return 0.0

        angles = []
        for line in lines:
            x1, y1, x2, y2 = line[0]
            angle = np.rad2deg(np.arctan2(y2 - y1, x2 - x1))
            angles.append(angle)

        # We are interested in lines close to horizontal or vertical
        filtered_angles = [a for a in angles if abs(a) < 45 or abs(abs(a) - 90) < 45]
        if not filtered_angles:
            return 0.0
            
        # Get the median angle to find the dominant orientation
        median_angle = np.median(filtered_angles)
        
        # Correct for near-90-degree angles
        if abs(median_angle) > 45:
            median_angle = -(90 - abs(median_angle)) * np.sign(median_angle)
            
        return median_angle

    def _rotate_image(self, img: np.ndarray, angle: float) -> np.ndarray:
        """Rotates the image to correct for skew."""
        (h, w) = img.shape[:2]
        center = (w // 2, h // 2)
        M = cv2.getRotationMatrix2D(center, angle, 1.0)
        # Use black background for rotated image
        return cv2.warpAffine(img, M, (w, h), flags=cv2.INTER_CUBIC, borderMode=cv2.BORDER_CONSTANT, borderValue=0)

    def _extract_lines_from_image(self, image_path: str) -> List[List[Tuple[int, int]]]:
        """Extracts line segments from a processed image."""
        if not HAVE_OPENCV:
            log_message("OpenCV not found. Cannot extract lines.")
            return []
        
        try:
            img = cv2.imread(image_path, cv2.IMREAD_GRAYSCALE)
            # Threshold to get black lines on white background, then invert
            _, binary = cv2.threshold(img, Config.LINE_DETECTION_THRESHOLD, 255, cv2.THRESH_BINARY_INV)
            
            # Find contours - Start with CHAIN_APPROX_SIMPLE for better initial reduction
            contours, _ = cv2.findContours(binary, cv2.RETR_LIST, cv2.CHAIN_APPROX_SIMPLE)
            
            lines = []
            for contour in contours:
                if len(contour) < 2:
                    continue
                
                # Apply Douglas-Peucker algorithm for initial simplification
                perimeter = cv2.arcLength(contour, closed=False)
                epsilon = Config.CONTOUR_EPSILON_FACTOR * perimeter
                simplified_contour = cv2.approxPolyDP(contour, epsilon, closed=False)
                
                # Convert to list of tuples
                points = [tuple(p[0]) for p in simplified_contour]
                
                # Apply angle-based filtering for even better reduction
                if len(points) > 2:
                    points = self._simplify_contour_by_angle(points)
                
                # Ensure adequate point density on curves
                if len(points) > 2:
                    points = self._ensure_segment_density(points)
                
                if len(points) >= 2:
                    lines.append(points)
                    
                    # Log simplification stats for debugging
                    original_count = len(contour)
                    final_count = len(points)
                    reduction_pct = ((original_count - final_count) / original_count * 100) if original_count > 0 else 0
                    if original_count > 10:  # Only log significant simplifications
                        log_message(f"Contour simplified: {original_count} -> {final_count} points ({reduction_pct:.1f}% reduction)")
            
            # Sort lines by architectural priority (large structures first)
            return self._sort_lines_by_priority(lines)

        except Exception as e:
            log_message(f"Error extracting lines: {e}")
            return []

    def _sort_lines_by_priority(self, lines: List[List[Tuple[int, int]]]) -> List[List[Tuple[int, int]]]:
        """Sorts lines based on size to draw large structures first."""
        if not lines: return []

        shape_data = []
        for line in lines:
            xs = [p[0] for p in line]
            ys = [p[1] for p in line]
            width = max(xs) - min(xs)
            height = max(ys) - min(ys)
            # Use diagonal of bounding box as a measure of size
            size = (width**2 + height**2)**0.5
            shape_data.append({'line': line, 'size': size})
        
        # Sort descending by size
        shape_data.sort(key=lambda s: s['size'], reverse=True)
        
        return [s['line'] for s in shape_data]

    def _capture_screenshot(self) -> Optional[str]:
        """Captures the full screen."""
        try:
            img = pag.screenshot()
            os.makedirs(Config.SCREENSHOT_DIR, exist_ok=True)
            filename = f"batch_{self.batch_count:03d}_snapshot.png"
            path = os.path.join(Config.SCREENSHOT_DIR, filename)
            img.save(path)
            log_message(f"Screenshot saved: {filename}")
            return path
        except Exception as e:
            log_message(f"Screenshot failed: {e}")
            return None

    def toggle_polar(self):
        """Toggles AutoCAD's Polar Tracking mode (F10)."""
        self.is_polar_on = not self.is_polar_on
        log_message(f"F10 pressed: Toggling Polar Tracking -> {'ON' if self.is_polar_on else 'OFF'}")
        pag.press('f10')
        time.sleep(random.uniform(*Config.DELAY_AFTER_KEY))

    def toggle_osnap(self):
        """Toggles AutoCAD's Object Snap mode (F3)."""
        self.is_osnap_on = not self.is_osnap_on
        log_message(f"F3 pressed: Toggling Object Snap -> {'ON' if self.is_osnap_on else 'OFF'}")
        pag.press('f3')
        time.sleep(random.uniform(*Config.DELAY_AFTER_KEY))

    def toggle_ortho(self):
        """Toggles AutoCAD's Ortho mode (F8)."""
        self.is_ortho_on = not self.is_ortho_on
        log_message(f"F8 pressed: Toggling Ortho Mode -> {'ON' if self.is_ortho_on else 'OFF'}")
        pag.press('f8')
        time.sleep(random.uniform(*Config.DELAY_AFTER_KEY))

    def toggle_snap(self):
        """Toggles AutoCAD's Grid Snap mode (F7)."""
        self.is_snap_on = not self.is_snap_on
        log_message(f"F7 pressed: Toggling Snap Mode -> {'ON' if self.is_snap_on else 'OFF'}")
        pag.press('f7')
        time.sleep(random.uniform(*Config.DELAY_AFTER_KEY))


def main():
    """Entry point and argument parsing."""
    parser = argparse.ArgumentParser(description="AutoCAD Architect Pro v2.0")
    parser.add_argument("--image", help="Path to a local PNG/JPG image to trace.")
    args = parser.parse_args()

    image_file = args.image
    if not image_file:
        log_message("No image provided via command line. Opening file dialog...")
        image_file = prompt_for_image_file()

    if not image_file:
        log_message("No image selected. Exiting.")
        return

    try:
        app = AutoCADArchitect(image_path=image_file)
        app.run()
    except Exception as e:
        log_message(f"\nFATAL ERROR: An unexpected error occurred: {e}")
        import traceback
        log_message(traceback.format_exc())
    finally:
        log_message("Script finished.")


if __name__ == "__main__":
    main()
