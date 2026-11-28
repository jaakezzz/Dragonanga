"""Dragonanga engine tester (Fairy-Stockfish).

Engine: the app looks for dragonanga-engine (or stockfish) next to itself, otherwise it asks
for the file. You can also pass the path as an argument or set DRAGONANGA_ENGINE.

Modes (the three buttons never reset the game, so you can swap sides mid-game)
  * Play as White / Play as Black   the engine plays the other side (board turns to match)
  * Analysis Mode                   you move both sides, the engine never plays by itself
  * New Game                        back to the starting position, keeps the current mode
                                    (it asks first, unless you ticked "Do not ask again")

Position
  * Import Position   paste a FEN written with the designer letters
                      (S Soldier, G Guard, E Elephant, H Horse, D Dragon,
                       Q Queen Fairy, K King, F Fairy, M Minister)
                      or raw engine letters; the app converts it for the engine.
  * The FEN in the status line is shown in designer letters too.

Engine strength
  * Strength 1-8     how well the engine plays when it moves (1 weakest, 8 full strength).
                     The analysis (Eval / Lines / Suggestion) always runs at full strength.
                     At 8 the engine thinks for the Think Time below; levels 1-7 use short
                     fixed times, like the levels on Lichess.

Analysis (a second engine analyses the position on the board all the time, in every mode)
  * Eval [ ]         bar + score + depth, from White's point of view: +0.3 = White is ahead
  * Lines [ ]        the engine's best lines in designer notation (piece letter + square, x = capture,
                     =F promotion, + check, # mate), in a box beside two spin boxes:
                     Lines (1-5 lines worked out) and Threads (CPU threads used, default 2)
  * Suggestion [ ]   blue arrow for the engine's best move on your turn
  The three boxes only show or hide things; they never restart the engine's calculation. It only
  starts again when the position changes, or when you change Lines or Threads.

Visual Settings (button at the right end of the Eval line; everything changes at once)
  * Pieces            Simple tokens (built in) or any picture set found in the pieces/ folder,
                      with a Dragon beside the list as a preview
  * Board colors      Classic (wood), Green (chess.com), Blue (Lichess) or Custom: two swatches open
                      a colour picker (click or drag, RGB boxes, hex code); a 4-square preview
  * Engine lines      Top (above the Eval line) or Bottom (at the bottom of the window)
  * Light / Dark      the sliding sun / moon switch; it themes every window of the app

Settings (settings.json in your user folder; delete it to start again with the defaults)
  Remembered: piece set, board colors, Light / Dark mode, where the engine lines go,
  Eval / Lines / Suggestion / Move List, number of lines and threads, the board position
  (alignment), and whether New Game asks first ("confirm_new_game").
  Windows %APPDATA%\\Dragonanga, Linux ~/.config/Dragonanga (or $DRAGONANGA_CONFIG for any file).
  The game is remembered too: after every move the whole game (moves and variations, as PGN)
  is written to the settings file ("active_pgn"), with the position you were on, who was playing
  whom and which way the board faced, and the app opens with it. New Game clears it.

Move list
  * Move List        tick it to show the game next to the board in designer notation. Click a move
                     to jump to that position. Playing a different move from an earlier position
                     starts a variation (shown in brackets).
  * Right click a move   "Delete Moves": removes that move and everything after it (asks first).
                     Inside a variation only that variation is touched; the first move of a variation
                     removes the whole variation; a variation that branched at the same move moves up.
  * Undo Move / Redo Move   step back / forward (against the engine: your move and its reply)
  * Import PGN / Export PGN   below the list; variations are kept

Pieces (chosen in Visual Settings)
  * Picture sets go in the pieces/ folder, e.g. pieces/Handmade/white-soldier.png ... black-minister.png
    (python play_dragonanga.py --check-pieces tells you what was found)

Drawing
  * Right click + drag   arrow (Shift red, Ctrl orange, Alt purple); right click a square = circle
  * Left click           select / move, and clears the drawings
"""
import bisect
import collections
import colorsys
import datetime
import html
import json
import math
import os
import re
import signal
import subprocess
import sys
import threading
import cairo
import gi

gi.require_version("Gtk", "3.0")
from gi.repository import Gtk, Gdk, GLib, Pango

# ---------------------------------------------------------------------------
# Piece display and notation.  The ENGINE letters are the ones in variant.cpp,
# the FEN and the UCI promotion suffixes.  The DESIGNER letters are what you
# see on screen, in the FEN box and in the move lists.
#   engine letter -> (designer letter, name)
# ---------------------------------------------------------------------------
PIECE_DISPLAY = {
    "P": ("S", "Soldier"),
    "I": ("G", "Guard"),
    "E": ("E", "Elephant"),
    "H": ("H", "Horse"),
    "D": ("D", "Dragon"),
    "K": ("Q", "Queen Fairy"),  # engine KING type (royal), moves like a fers
    "C": ("K", "King"),         # engine COMMONER
    "F": ("F", "Fairy"),
    "M": ("M", "Minister"),
}
ENGINE_TO_DESIGNER = {e: d for e, (d, _) in PIECE_DISPLAY.items()}
DESIGNER_TO_ENGINE = {d: e for e, d in ENGINE_TO_DESIGNER.items()}
DESIGNER_ONLY = set(DESIGNER_TO_ENGINE) - set(ENGINE_TO_DESIGNER)  # S G Q
ENGINE_ONLY = set(ENGINE_TO_DESIGNER) - set(DESIGNER_TO_ENGINE)    # P I C

AUTO, DESIGNER, ENGINE = "auto", "designer", "engine"
NOTATION_CHOICES = (
    ("Auto-detect", AUTO),
    ("Designer letters (S G E H D Q K F M)", DESIGNER),
    ("Engine letters (P I E H D K C F M)", ENGINE),
)

MODES = {
    "white": ({"w"}, "Playing White"),
    "black": ({"b"}, "Playing Black"),
    "analysis": ({"w", "b"}, "Analysis"),
}

SIDE_WIDTH = 250   # width of the move list panel in pixels
MAX_INDENT = 8     # deepest variation level that is indented further
DRAG_START_PIXELS = 5   # with the button held, the pointer must move this far before a piece is picked up
DEFAULT_LINES = 3  # engine lines calculated / shown to start with
MAX_LINES = 5      # most lines the Lines box can show
DEFAULT_THREADS = 2
MAX_PLIES = 200    # safety limit on the plies of one line (the engine's own limit is 246); a line is
                   # converted whole and the Lines box clips it to the width of the window
TOOLTIP_WIDTH = 90 # width of the tooltip that shows a whole engine line, in characters (it wraps there)
GRIP_MIN_GAP = 40  # blank pixels beside / below the board before its alignment grips appear
ALIGN_STOPS = (0.0, 0.5, 1.0)   # left / centre / right (top / centre / bottom): what double-click cycles
ANALYSIS_HASH_MB = 128    # memory of the always-on analysis engine
LINES_BOX_HEIGHT = 76     # pixels: the Lines box is about three lines tall, more lines scroll
WINDOW_SIZE = (840, 780)  # wide enough for the toolbar; the move list fits in the space beside the board

# Strength levels 1-8, the same scheme the Lichess / Pychess AI levels use: Fairy-Stockfish's
# "Skill Level" option (it deliberately picks weaker moves) plus a depth cap and a time limit per
# move.   level -> (Skill Level, depth cap or None, milliseconds per move or None = Think Time)
STRENGTH_LEVELS = {
    1: (-9, 5, 50),
    2: (-5, 5, 100),
    3: (-1, 5, 150),
    4: (3, 5, 200),
    5: (7, 5, 300),
    6: (11, 8, 400),
    7: (16, 13, 500),
    8: (20, None, None),   # full strength: Skill Level 20 (off), no depth cap, Think Time
}
DEFAULT_STRENGTH = 8
FULL_SKILL = 20            # Fairy-Stockfish's "Skill Level" when no handicap is wanted


def strength_settings(level, think_ms):
    """Strength level 1-8 and the Think Time (ms) -> (skill_level, depth_cap_or_None, movetime_ms)."""
    level = max(1, min(8, int(level)))
    skill, depth, movetime = STRENGTH_LEVELS[level]
    return skill, depth, (think_ms if movetime is None else min(movetime, think_ms))


def display_piece(letter):
    """Engine letter (any case) -> (designer letter, name) for drawing."""
    return PIECE_DISPLAY.get(letter.upper(), (letter.upper(), ""))


# Arrow / circle colours (r, g, b)
BRUSHES = {
    "green": (0.08, 0.47, 0.11),
    "red": (0.74, 0.16, 0.16),
    "orange": (0.90, 0.56, 0.00),
    "purple": (0.55, 0.25, 0.75),
}
BEST_COLOR = (0.10, 0.42, 0.88)  # engine best-move arrow (blue)


# ---------------------------------------------------------------------------
# Pure helpers (no GTK needed)
# ---------------------------------------------------------------------------
def screen_to_sq(r, c, flipped):
    """Screen row/column (0,0 = top-left) -> square name such as 'e4'."""
    if flipped:
        r, c = 7 - r, 7 - c
    return f"{chr(ord('a') + c)}{8 - r}"


def sq_to_screen(name, flipped):
    """Square name -> screen (row, column)."""
    c = ord(name[0]) - ord("a")
    r = 8 - int(name[1])
    if flipped:
        r, c = 7 - r, 7 - c
    return r, c


def point_to_sq(x, y, size, flipped):
    """Pixel position -> square name, or None if outside the board."""
    sq_size = size / 8.0
    if sq_size <= 0 or x < 0 or y < 0:
        return None
    c = int(x // sq_size)
    r = int(y // sq_size)
    if not (0 <= r < 8 and 0 <= c < 8):
        return None
    return screen_to_sq(r, c, flipped)


def board_layout(width, height, align_x, align_y):
    """Where the board sits in its drawing area: (size, left, top, free_x, free_y).  The board is a square
    of the shorter side; the blank space left over (free_x beside it, free_y below it) is shared out by
    the alignment fractions (0 = left / top, 0.5 = centre, 1 = right / bottom)."""
    size = max(0, min(width, height))
    free_x, free_y = max(0, width - size), max(0, height - size)
    return (size, int(round(free_x * min(1.0, max(0.0, align_x)))),
            int(round(free_y * min(1.0, max(0.0, align_y)))), free_x, free_y)


def next_align_stop(value):
    """Double-click on a grip: the stop after the one nearest to `value` (left -> centre -> right -> left)."""
    nearest = min(range(len(ALIGN_STOPS)), key=lambda i: abs(ALIGN_STOPS[i] - value))
    return ALIGN_STOPS[(nearest + 1) % len(ALIGN_STOPS)]


def snap_align(fraction, free, tolerance=8):
    """Dragging: clamp to 0..1 and stick to the centre when within `tolerance` pixels of it."""
    fraction = min(1.0, max(0.0, fraction))
    if free > 0 and abs(fraction - 0.5) * free <= tolerance:
        return 0.5
    return fraction


GRIP_COLOUR = (0.5, 0.5, 0.5, 0.85)       # the grips: grey, blue while the pointer is on one
GRIP_ACTIVE = (0.2, 0.52, 0.95, 1.0)
GRIP_LONG, GRIP_SHORT, GRIP_GAP = 20, 12, 4    # the three little lines: size of the mark, distance to the board


def grip_rects(width, height, left, top, size, free_x, free_y):
    """The two alignment grips as (x, y, w, h) rectangles, or None while there is too little blank space.
    'x' (three upright lines, drags sideways) sits by the bottom-right corner of the board, or the bottom-left
    one when the board is already against the right edge.  'y' (three flat lines, drags up and down) sits under
    the bottom-right corner, or above the top-right one when the board is already at the bottom."""
    out = {"x": None, "y": None}
    if free_x >= GRIP_MIN_GAP:
        x = left + size + GRIP_GAP
        if x + GRIP_SHORT > width:
            x = left - GRIP_GAP - GRIP_SHORT
        out["x"] = (x, top + size - GRIP_LONG, GRIP_SHORT, GRIP_LONG)
    if free_y >= GRIP_MIN_GAP:
        y = top + size + GRIP_GAP
        if y + GRIP_SHORT > height:
            y = top - GRIP_GAP - GRIP_SHORT
        out["y"] = (left + size - GRIP_LONG, y, GRIP_LONG, GRIP_SHORT)
    return out


def hit_grip(rects, x, y, slop=5):
    """Which grip ('x' or 'y') is under the point, if any (a few pixels of slack make it easy to catch)."""
    for name, rect in rects.items():
        if rect and rect[0] - slop <= x <= rect[0] + rect[2] + slop and rect[1] - slop <= y <= rect[1] + rect[3] + slop:
            return name
    return None


def draw_grip(cr, rect, vertical_lines, colour):
    """Three short lines in `rect`: upright ones for the sideways grip, flat ones for the up-down grip."""
    x, y, w, h = rect
    cr.set_source_rgba(*colour)
    for i in range(3):
        if vertical_lines:
            cr.rectangle(x + 1 + i * 4, y, 2, h)
        else:
            cr.rectangle(x, y + 1 + i * 4, w, 2)
        cr.fill()


def eval_margins(left, size, avail, min_width):
    """(start margin, end margin) that give the Eval bar line the board's width, starting at the board's left
    edge.  `avail` is the room up to the buttons.  Never so large that the line needs more room than there is
    (that would make the window grow), so a board pushed right gets a shorter bar that ends at the buttons."""
    start = max(0, min(left, avail - min_width))
    end = max(0, min(avail - start - size, avail - start - min_width))
    return int(start), int(end)


def other_side(side):
    return "b" if side == "w" else "w"


def position_cmd(start_fen, moves):
    """UCI 'position' command for the start position (or an imported FEN) plus moves."""
    base = f"position fen {start_fen}" if start_fen else "position startpos"
    return base + (" moves " + " ".join(moves) if moves else "")


def undo_length(start_stm, n_moves, human_sides):
    """How many plies to keep after 'Undo Move', or None if there is nothing to undo.

    Takes back plies until it is a human side's turn again (so against the engine
    that is your move and its reply; in Analysis Mode it is a single ply)."""
    def stm_after(k):
        return start_stm if k % 2 == 0 else other_side(start_stm)
    if n_moves == 0:
        return None
    k = n_moves - 1
    while k > 0 and stm_after(k) not in human_sides:
        k -= 1
    return k if stm_after(k) in human_sides else None


def parse_info_line(line, stm):
    """Parse a UCI 'info' line.

    UCI scores are from the point of view of the side to move (stm), which is
    why they looked "always positive" when the engine played Black.  Returns a
    dict with the score converted to White's point of view, or None for lines
    that carry no usable score (or only a bound).
    """
    cp_m = re.search(r"\bscore\s+cp\s+(-?\d+)", line)
    mate_m = re.search(r"\bscore\s+mate\s+(-?\d+)", line)
    if not (cp_m or mate_m):
        return None
    if " lowerbound" in line or " upperbound" in line:
        return None
    sign = 1 if stm == "w" else -1
    cp = mate = None
    if mate_m:
        mate = int(mate_m.group(1)) * sign
        score = f"#{mate}"  # '#3' White mates in 3, '#-3' Black mates in 3
    else:
        cp = int(cp_m.group(1)) * sign
        score = f"{cp / 100.0:+.2f}"
    depth_m = re.search(r"\bdepth\s+(\d+)", line)
    mpv_m = re.search(r"\bmultipv\s+(\d+)", line)
    pv_m = re.search(r"\bpv\s+(.+)$", line)
    return {
        "depth": int(depth_m.group(1)) if depth_m else None,
        "multipv": int(mpv_m.group(1)) if mpv_m else 1,
        "score": score,
        "cp": cp,          # centipawns from White's point of view (None when there is a mate score)
        "mate": mate,      # moves to mate, + = White mates, - = Black mates (None when there is none)
        "pv": pv_m.group(1).split() if pv_m else [],
    }


def format_eval(info):
    depth = info["depth"] if info["depth"] is not None else "?"
    return f"{info['score']} | Depth: {depth}"


def format_eval_short(info):
    """Score for the eval bar: one decimal ('+0.3', '-1.2') or a mate ('#3', '#-3')."""
    if info is None:
        return "--"
    if info.get("mate") is not None:
        return f"#{info['mate']}"
    tenths = int(abs(info["cp"]) / 10.0 + 0.5)          # rounded half up, the same for both signs
    if tenths == 0:
        return "+0.0"                                   # never "-0.0"
    return f"{'-' if info['cp'] < 0 else '+'}{tenths / 10.0:.1f}"


def eval_fraction(info):
    """How much of the eval bar is White's (0 = Black is winning, 1 = White is winning).  The same
    curve Lichess uses for its bar: 50 % at 0.00, ~73 % at +1.00, ~97 % at +10."""
    if info is None:
        return 0.5
    if info.get("mate") is not None:
        return 1.0 if info["mate"] > 0 else 0.0
    return 1.0 / (1.0 + math.exp(-0.00368208 * info["cp"]))


def format_line_row(info):
    depth = info["depth"] if info["depth"] is not None else "?"
    return f"{info['score']:>7}  d{depth:<3} {info.get('text', '')}"


def format_line_tooltip(info):
    """The whole engine line for the tooltip: a heading, then the numbered moves as ONE paragraph.  The
    tooltip's label wraps it (see on_line_tooltip); breaking it here as well would wrap it twice."""
    depth = info["depth"] if info["depth"] is not None else "?"
    return f"{info['score']}   depth {depth}\n{info.get('text', '')}"


# ----- colours: board colour schemes and the Light / Dark themes ----------------------------------------
HEX_COLOUR = re.compile(r"^#?([0-9a-fA-F]{3}|[0-9a-fA-F]{6})$")


def parse_hex_colour(text):
    """'#RRGGBB' -> (r, g, b) as 0-255 ints, or None.  The '#' and the case are optional, '#abc' works too."""
    match = HEX_COLOUR.match(text.strip()) if isinstance(text, str) else None
    if not match:
        return None
    digits = match.group(1)
    if len(digits) == 3:
        digits = "".join(ch * 2 for ch in digits)
    return int(digits[0:2], 16), int(digits[2:4], 16), int(digits[4:6], 16)


def to_hex(rgb):
    """(r, g, b) as 0-255 -> '#RRGGBB'."""
    return "#%02X%02X%02X" % tuple(max(0, min(255, int(round(v)))) for v in rgb)


def hex_to_unit(text):
    """'#RRGGBB' -> (r, g, b) as 0..1, the way cairo wants them."""
    r, g, b = parse_hex_colour(text)
    return r / 255.0, g / 255.0, b / 255.0


def rgb_to_hsv(rgb):
    """(r, g, b) 0-255 -> (hue, saturation, value), each 0..1."""
    return colorsys.rgb_to_hsv(rgb[0] / 255.0, rgb[1] / 255.0, rgb[2] / 255.0)


def hsv_to_rgb(h, s, v):
    """(hue, saturation, value) 0..1 -> (r, g, b) as 0-255 ints."""
    r, g, b = colorsys.hsv_to_rgb(h, s, v)
    return int(round(r * 255)), int(round(g * 255)), int(round(b * 255))


def relative_luminance(rgb):
    """How bright a colour looks (0 black .. 1 white); rgb is 0..1."""
    def lin(c):
        return c / 12.92 if c <= 0.03928 else ((c + 0.055) / 1.055) ** 2.4
    return 0.2126 * lin(rgb[0]) + 0.7152 * lin(rgb[1]) + 0.0722 * lin(rgb[2])


def contrast_ratio(a, b):
    la, lb = relative_luminance(a), relative_luminance(b)
    return (max(la, lb) + 0.05) / (min(la, lb) + 0.05)


# Board colour schemes: key -> (name, light square, dark square).
#   classic  the wood colours the board always had
#   green    the chess.com board (light #EBECD0, dark #739552)
#   blue     the Lichess "blue" board (light #DEE3E6, dark #8CA2AD)
BOARD_SCHEMES = {
    "classic": ("Classic", "#EDD9B5", "#B58763"),
    "green": ("Green", "#EBECD0", "#739552"),
    "blue": ("Blue", "#DEE3E6", "#8CA2AD"),
}
CUSTOM = "custom"
SCHEME_CHOICES = [(key, entry[0]) for key, entry in BOARD_SCHEMES.items()] + [(CUSTOM, "Custom")]
DEFAULT_BOARD_SCHEME = "classic"


def scheme_hexes(scheme, custom_light=None, custom_dark=None):
    """(light square, dark square) as '#RRGGBB' for a scheme; Custom uses the two given colours."""
    if scheme == CUSTOM:
        return (custom_light or BOARD_SCHEMES[DEFAULT_BOARD_SCHEME][1],
                custom_dark or BOARD_SCHEMES[DEFAULT_BOARD_SCHEME][2])
    entry = BOARD_SCHEMES.get(scheme) or BOARD_SCHEMES[DEFAULT_BOARD_SCHEME]
    return entry[1], entry[2]


HIGHLIGHT_DEFAULT_HEX = "#FFFF33"       # the Custom board's highlight until a colour is chosen
HIGHLIGHT_MARK_ALPHA = 0.50             # a chosen highlight colour is laid over the square this strongly
HIGHLIGHT_SELECT_ALPHA = 0.70           # ... and a little stronger on the square you have selected
MARKER_ALPHA = 0.55                     # a chosen marker colour (the legal-move dots and X)


def black_or_white(square):
    """Pure black or pure white, whichever reads better on this colour (r, g, b as 0..1)."""
    black, white = (0.0, 0.0, 0.0), (1.0, 1.0, 1.0)
    return black if contrast_ratio(square, black) >= contrast_ratio(square, white) else white


def default_marker_hex(dark_hex):
    """The colour of the Custom board's dots until one is chosen: black on a light-ish board, white on a dark one."""
    return "#000000" if relative_luminance(hex_to_unit(dark_hex)) > 0.2 else "#FFFFFF"


def board_colours(scheme, custom_light=None, custom_dark=None, high_contrast=False,
                  custom_highlight=None, custom_marker=None):
    """Everything draw_board needs to know about colour (r, g, b as 0..1, alphas where see-through):
    the two squares, the mark on the last move, the selected square, the legal-move dots and the
    coordinate letters.  The marks are drawn over the square, so they work on any colours.
    Coordinates take the colour of the opposite squares (light squares carry the dark squares' colour and
    the other way round); if the two are exactly the same colour that would be invisible, so they are
    black or white instead.  high_contrast=True always writes them in black or white, whichever reads
    better on their square.
    custom_highlight / custom_marker ('#RRGGBB' or None = the default look) only count for the Custom board:
    the highlight is the wash on the last move and on the selected square, the marker is the dots and X."""
    light_hex, dark_hex = scheme_hexes(scheme, custom_light, custom_dark)
    light, dark = hex_to_unit(light_hex), hex_to_unit(dark_hex)

    def letters(square, other):
        if high_contrast or square == other:
            return black_or_white(square)
        return other

    select = (0.98, 0.82, 0.10, 0.70)
    if scheme in ("classic", "blue"):    # the Lichess look: a green-yellow wash, green dots
        mark = (155 / 255.0, 199 / 255.0, 0.0, 0.41)
        dot = (0.15, 0.65, 0.25, 0.75)
    else:                                # the chess.com look: a yellow wash, grey dots
        mark = (1.0, 1.0, 0.2, 0.5)
        dot = (0.0, 0.0, 0.0, 0.30) if relative_luminance(dark) > 0.2 else (1.0, 1.0, 1.0, 0.40)
        if scheme == CUSTOM:
            if parse_hex_colour(custom_highlight):
                wash = hex_to_unit(custom_highlight)
                mark, select = wash + (HIGHLIGHT_MARK_ALPHA,), wash + (HIGHLIGHT_SELECT_ALPHA,)
            if parse_hex_colour(custom_marker):
                dot = hex_to_unit(custom_marker) + (MARKER_ALPHA,)
    return {
        "light": light, "dark": dark,
        "mark": mark, "select": select, "dot": dot,
        "letters_on_light": letters(light, dark), "letters_on_dark": letters(dark, light),
    }


CLASSIC_COLOURS = board_colours(DEFAULT_BOARD_SCHEME)

# Light and Dark mode.  "surface" is the colour of the boxes you read from: the move list, the
# engine Lines box, and (in Light mode) the white part of the evaluation bar.
LIGHT_SURFACE = "#FFFFFF"
THEMES = {
    "light": {
        "surface": LIGHT_SURFACE, "text": "#2E3436",
        "bar_white": hex_to_unit(LIGHT_SURFACE), "bar_dark": (0.18, 0.18, 0.18),
        "bar_edge": (0.45, 0.45, 0.45), "bar_mark": (0.5, 0.5, 0.5, 0.9),
        "muted": "#7A7A7A", "current_bg": "#FFE082", "current_fg": "#000000",
    },
    "dark": {
        "surface": "#262626", "text": "#EEEEEC",
        "bar_white": (0.92, 0.92, 0.92), "bar_dark": (0.07, 0.07, 0.07),
        "bar_edge": (0.42, 0.42, 0.42), "bar_mark": (0.5, 0.5, 0.5, 0.9),
        "muted": "#9A9A9A", "current_bg": "#8A6A00", "current_fg": "#FFFFFF",
    },
}
DEFAULT_THEME = "light"


def theme_css(theme):
    """The style sheet that goes on top of GTK's own theme: the reading boxes get the surface colour."""
    return (
        ".dragon-surface, .dragon-surface viewport, .dragon-surface text "
        f"{{ background-color: {theme['surface']}; color: {theme['text']}; }}\n"
        "button.compact { padding: 0px 8px; min-height: 0px; min-width: 0px; }\n"
        "button.pausebtn { padding: 3px 5px; min-height: 0px; min-width: 0px; }\n"
    ).encode()


_theme_provider = None
_dark_titlebars = False


def apply_gtk_theme(name):
    """Switch the whole app (every window and dialog) to Light or Dark mode and return the theme.
    GTK's built-in Adwaita theme is used on every system, because it has a dark variant."""
    global _theme_provider, _dark_titlebars
    theme = THEMES.get(name) or THEMES[DEFAULT_THEME]
    _dark_titlebars = theme is THEMES["dark"]
    try:
        settings = Gtk.Settings.get_default()
        if settings is not None:
            settings.set_property("gtk-theme-name", "Adwaita")
            settings.set_property("gtk-application-prefer-dark-theme", _dark_titlebars)
    except Exception:
        pass
    try:
        screen = Gdk.Screen.get_default()
        if screen is not None:
            if _theme_provider is None:
                _theme_provider = Gtk.CssProvider()
                Gtk.StyleContext.add_provider_for_screen(
                    screen, _theme_provider, Gtk.STYLE_PROVIDER_PRIORITY_APPLICATION)
            _theme_provider.load_from_data(theme_css(theme))
    except Exception:
        pass            # cosmetic: without the style sheet the boxes simply keep the theme's own colours
    return theme


def set_titlebar_dark(window):
    """Windows draws the title bar itself, so GTK's theme does not reach it: ask Windows for a dark
    one (or a light one) to match.  Does nothing on other systems, or if anything is missing."""
    if os.name != "nt":
        return
    try:
        import ctypes
        gdk_window = window.get_window()
        if gdk_window is None:
            return
        get_pointer = ctypes.pythonapi.PyCapsule_GetPointer
        get_pointer.restype = ctypes.c_void_p
        get_pointer.argtypes = [ctypes.py_object, ctypes.c_char_p]
        gdk = ctypes.CDLL("libgdk-3-0.dll")
        gdk.gdk_win32_window_get_handle.restype = ctypes.c_void_p
        gdk.gdk_win32_window_get_handle.argtypes = [ctypes.c_void_p]
        hwnd = gdk.gdk_win32_window_get_handle(get_pointer(gdk_window.__gpointer__, None))
        if not hwnd:
            return
        value = ctypes.c_int(1 if _dark_titlebars else 0)
        for attribute in (20, 19):       # DWMWA_USE_IMMERSIVE_DARK_MODE (19 before Windows 10 20H1)
            ctypes.windll.dwmapi.DwmSetWindowAttribute(
                ctypes.c_void_p(hwnd), attribute, ctypes.byref(value), ctypes.sizeof(value))
    except Exception:
        pass


def watch_titlebar(window):
    """Give a window the right title bar each time it appears (Windows only)."""
    if os.name == "nt":
        window.connect("map", lambda *_: set_titlebar_dark(window))


# ----- settings file ---------------------------------------------------------
LINES_POSITIONS = ("top", "bottom")
DEFAULT_LINES_POSITION = "top"

SETTINGS_DEFAULTS = {
    "piece_set": None,          # name of the piece set (None = the default one)
    "show_eval": True,
    "show_lines": False,
    "show_suggestion": False,
    "show_move_list": False,
    "lines": DEFAULT_LINES,
    "threads": DEFAULT_THREADS,
    "board_scheme": DEFAULT_BOARD_SCHEME,
    "custom_light": None,       # '#RRGGBB' of the Custom board, None = not chosen yet
    "custom_dark": None,
    "custom_highlight": None,   # the Custom board's highlight (last move, selected square) / marker (dots, X)
    "custom_marker": None,      # colours: '#RRGGBB', None = the default look
    "lines_position": DEFAULT_LINES_POSITION,
    "theme": DEFAULT_THEME,
    "high_contrast_coords": False,   # coordinates forced to black / white
    "board_align_x": 0.0,       # where the board sits in blank space beside it: 0 = left, 0.5 = centre, 1 = right
    "board_align_y": 0.0,       # ... and in blank space below it: 0 = top, 0.5 = centre, 1 = bottom
    "confirm_new_game": True,   # New Game asks first; "Do not ask again" in that question turns this off
    "active_pgn": None,         # the game being played (PGN text with its variations), None = nothing to restore
    "active_position": None,    # the UCI moves, space-separated, to the position that was on the board
                                # ("" = the start position; None = not known: show the end of the main line)
    "active_mode": None,        # who was playing: "white", "black" or "analysis" (None = not known: Play as White)
    "active_flipped": None,     # board turned round (None = not known)
}                               # (the last three are only ever stored together with a game)
MAX_SAVED_GAME = 2000000        # characters: a bigger "active_pgn" in the file is ignored (it is not a game)


def max_threads():
    """Most threads the Threads box offers: one per logical CPU of this computer (at most 32)."""
    return max(1, min(32, os.cpu_count() or 4))


def settings_path():
    """Where the settings live: DRAGONANGA_CONFIG if set, else the usual per-user config folder."""
    override = os.environ.get("DRAGONANGA_CONFIG")
    if override:
        return override
    if os.name == "nt":
        base = os.environ.get("APPDATA") or os.path.join(os.path.expanduser("~"), "AppData", "Roaming")
    elif sys.platform == "darwin":
        base = os.path.join(os.path.expanduser("~"), "Library", "Application Support")
    else:
        base = os.environ.get("XDG_CONFIG_HOME") or os.path.join(os.path.expanduser("~"), ".config")
    return os.path.join(base, "Dragonanga", "settings.json")


def sanitize_settings(raw):
    """Settings read from a file -> a complete dict with every value valid (bad or missing ones fall
    back to the defaults, so a damaged or hand-edited file can never break the start-up)."""
    out = dict(SETTINGS_DEFAULTS)
    if not isinstance(raw, dict):
        return out
    for key in ("show_eval", "show_lines", "show_suggestion", "show_move_list", "high_contrast_coords",
                "confirm_new_game"):
        if isinstance(raw.get(key), bool):
            out[key] = raw[key]
    for key, low, high in (("lines", 1, MAX_LINES), ("threads", 1, max_threads())):
        value = raw.get(key)
        if isinstance(value, int) and not isinstance(value, bool):
            out[key] = max(low, min(high, value))
    if isinstance(raw.get("piece_set"), str):
        out["piece_set"] = raw["piece_set"]
    out["threads"] = min(out["threads"], max_threads())
    schemes = [key for key, _name in SCHEME_CHOICES]
    for key, allowed in (("board_scheme", schemes), ("lines_position", LINES_POSITIONS), ("theme", list(THEMES))):
        value = raw.get(key)
        if isinstance(value, str) and value in allowed:     # (a list or number in the file must not crash this)
            out[key] = value
    for key in ("custom_light", "custom_dark", "custom_highlight", "custom_marker"):
        rgb = parse_hex_colour(raw.get(key))
        out[key] = to_hex(rgb) if rgb else None
    for key in ("board_align_x", "board_align_y"):
        value = raw.get(key)
        if isinstance(value, (int, float)) and not isinstance(value, bool) and math.isfinite(value):
            out[key] = max(0.0, min(1.0, float(value)))
    game, at = raw.get("active_pgn"), raw.get("active_position")
    if isinstance(game, str) and game.strip() and len(game) <= MAX_SAVED_GAME:
        out["active_pgn"] = game
        if isinstance(at, str) and re.fullmatch(r"[a-z0-9 ]*", at) and len(at) <= MAX_SAVED_GAME:
            out["active_position"] = " ".join(at.split())
        if isinstance(raw.get("active_mode"), str) and raw["active_mode"] in MODES:
            out["active_mode"] = raw["active_mode"]
        if isinstance(raw.get("active_flipped"), bool):
            out["active_flipped"] = raw["active_flipped"]
    return out


def load_settings(path=None):
    try:
        with open(path or settings_path(), encoding="utf-8") as f:
            return sanitize_settings(json.load(f))
    except (OSError, ValueError):
        return sanitize_settings(None)       # no file yet, or an unreadable one: defaults


def save_settings(values, path=None):
    """Write the settings file (through a temporary file, so a crash cannot leave half a file).
    Returns False if it could not be written; the app carries on either way."""
    path = path or settings_path()
    try:
        os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
        tmp = path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(values, f, indent=2, sort_keys=True)
            f.write("\n")
            f.flush()
            try:
                os.fsync(f.fileno())          # on the disk before it replaces the old file: a power cut
            except OSError:                   # cannot leave an empty settings file behind
                pass
        os.replace(tmp, path)
        return True
    except OSError:
        return False


# ----- FEN / letter conversion ---------------------------------------------
def convert_letters(placement, table):
    """Translate the piece letters of a FEN piece-placement field, keeping case."""
    out = []
    for ch in placement:
        if ch.isalpha() and ch.upper() in table:
            t = table[ch.upper()]
            out.append(t if ch.isupper() else t.lower())
        else:
            out.append(ch)
    return "".join(out)


def engine_fen_to_designer(fen):
    """Engine FEN -> same FEN written with designer letters (only the placement changes)."""
    parts = fen.split()
    if parts:
        parts[0] = convert_letters(parts[0], ENGINE_TO_DESIGNER)
    return " ".join(parts)


def _compress_rank(squares):
    out, empty = [], 0
    for sq in squares:
        if sq is None:
            empty += 1
        else:
            if empty:
                out.append(str(empty))
                empty = 0
            out.append(sq)
    if empty:
        out.append(str(empty))
    return "".join(out)


def game_outcome(fen, in_check, prev_fen=None):
    """How a position in which the side to move has no legal moves ended (engine FEN letters).

    Returns (kind, winner): kind is 'draw', 'baremate', 'checkmate' or 'stalemate'; winner is 'w',
    'b' or None for a draw.

    Dragonanga rules: checkmate loses; stalemate WINS for the stalemated side; baremate means a lone
    Queen Fairy that makes a quiet (non-capturing) move loses at once while the opponent still has other
    pieces (and it is a draw if the opponent is a lone Queen Fairy too). The engine ends the game right
    after that move, so the side to move 'has no moves' then.
    prev_fen is the position before the last move (None at a loaded position, where no move has been
    played yet)."""
    parts = fen.split()
    stm = parts[1] if len(parts) > 1 else "w"
    mover = "b" if stm == "w" else "w"

    def pieces(side):
        return [ch.upper() for ch in parts[0] if ch.isalpha() and ch.isupper() == (side == "w")]

    def was_capture(before, after):
        """Did the last move capture? One fewer piece on the board than before."""
        count = lambda f: sum(ch.isalpha() for ch in f.split()[0])
        return count(before) > count(after)

    mover_bare = pieces(mover) == ["K"]             # engine letter K = Queen Fairy (royal)
    stm_not_bare = any(ch != "K" for ch in pieces(stm))
    quiet = bool(prev_fen) and not was_capture(prev_fen, fen)
    if mover_bare and not stm_not_bare and quiet:
        return "draw", None
    if mover_bare and stm_not_bare and quiet:
        return "baremate", stm
    if in_check:
        return "checkmate", mover
    return "stalemate", stm


def game_over_text(fen, in_check, prev_fen=None):
    """Message for a position in which the side to move has no legal moves (engine FEN letters)."""
    kind, winner = game_outcome(fen, in_check, prev_fen)
    name = {"w": "White", "b": "Black"}
    stm = fen.split()[1] if len(fen.split()) > 1 else "w"
    mover = other_side(stm)
    if kind == "draw":
        return "Game Over — Draw! Both sides are down to a lone Queen Fairy."
    if kind == "baremate":
        return (f"Game Over — Baremate! {name[mover]}'s lone Queen Fairy made a quiet move. "
                f"{name[winner]} wins.")
    if kind == "checkmate":
        return f"Game Over — Checkmate! {name[winner]} wins."
    return f"Game Over — Stalemate! {name[stm]} has no moves and wins."


def pgn_result(fen, in_check, prev_fen=None):
    """PGN result string for a finished position: '1-0', '0-1' or '1/2-1/2'."""
    return {"w": "1-0", "b": "0-1", None: "1/2-1/2"}[game_outcome(fen, in_check, prev_fen)[1]]


def parse_import_fen(text, notation=AUTO):
    """Turn a pasted FEN into an engine FEN.  Returns (engine_fen, notation_used).

    Raises ValueError with a readable message if the text is not a usable position.
    The engine itself accepts nonsense silently (missing royals, short ranks...), so
    everything is checked here first."""
    fields = text.split()
    if not fields:
        raise ValueError("Paste a FEN first.")
    placement = fields[0]
    letters = {ch.upper() for ch in placement if ch.isalpha()}

    if notation == AUTO:
        has_designer, has_engine = bool(letters & DESIGNER_ONLY), bool(letters & ENGINE_ONLY)
        if has_designer and has_engine:
            raise ValueError(
                "This FEN mixes designer letters (S, G, Q) with engine letters (P, I, C). "
                "Use one notation only."
            )
        notation = DESIGNER if has_designer else ENGINE
    # letter -> engine letter; engine notation is already what the engine wants
    table = DESIGNER_TO_ENGINE if notation == DESIGNER else {e: e for e in ENGINE_TO_DESIGNER}
    for ch in sorted(letters):
        if ch in table:
            continue
        if notation == DESIGNER and ch in ENGINE_ONLY:
            raise ValueError(
                f"'{ch}' is an engine letter (in designer notation it is {ENGINE_TO_DESIGNER[ch]}). "
                "Pick 'Engine letters' if this FEN came from the engine."
            )
        if notation == ENGINE and ch in DESIGNER_ONLY:
            raise ValueError(
                f"'{ch}' is a designer letter (the engine writes it {DESIGNER_TO_ENGINE[ch]}). "
                "Pick 'Designer letters' if this FEN uses designer notation."
            )
        raise ValueError(f"Unknown piece letter '{ch}'.")

    ranks = placement.split("/")
    if len(ranks) != 8:
        raise ValueError(f"A FEN needs 8 ranks separated by '/', this has {len(ranks)}.")
    rows = []
    for i, rank in enumerate(ranks):
        number = 8 - i
        squares = []
        for ch in rank:
            if ch in "12345678":
                squares.extend([None] * int(ch))
            elif ch.isalpha():
                t = table[ch.upper()]
                squares.append(t if ch.isupper() else t.lower())
            else:
                raise ValueError(f"Rank {number}: unexpected character '{ch}'.")
        if len(squares) != 8:
            raise ValueError(f"Rank {number} covers {len(squares)} squares instead of 8.")
        rows.append(squares)
    engine_placement = "/".join(_compress_rank(r) for r in rows)

    white_royals, black_royals = engine_placement.count("K"), engine_placement.count("k")
    if white_royals != 1 or black_royals != 1:
        raise ValueError(
            "Each side needs exactly one Queen Fairy (Q in designer letters, K in engine letters); "
            f"found {white_royals} for White and {black_royals} for Black."
        )

    stm = fields[1].lower() if len(fields) > 1 else "w"
    if stm not in ("w", "b"):
        raise ValueError(f"Side to move must be 'w' or 'b', not '{fields[1]}'.")
    half = fields[4] if len(fields) > 4 and fields[4].isdigit() else "0"
    full = fields[5] if len(fields) > 5 and fields[5].isdigit() and int(fields[5]) > 0 else "1"
    return f"{engine_placement} {stm} - - {half} {full}", notation


def fen_to_board(fen):
    """FEN -> {square: engine letter}."""
    board = {}
    for r, row in enumerate(fen.split()[0].split("/")[:8]):
        c = 0
        for ch in row:
            if ch.isdigit():
                c += int(ch)
            else:
                if c < 8:
                    board[f"{chr(97 + c)}{8 - r}"] = ch
                c += 1
    return board


# ----- designer move notation ----------------------------------------------
def designer_move(board, legal_before, move, check=False, mate=False):
    """One UCI move -> designer notation, e.g. 'Gc3', 'Ebxd4', 'Sc5=F', 'Ka7#'.

    board         {square: engine letter} before the move
    legal_before  every legal UCI move in that position (needed to disambiguate)
    The piece letter is always written (the Soldier is S); a file, rank or full square
    is added only when another identical piece could also reach the square."""
    frm, to, promo = move[:2], move[2:4], move[4:]
    piece = board.get(frm)
    if piece is None:
        raise ValueError(f"no piece on {frm}")
    sym = display_piece(piece)[0]
    rivals = {m[:2] for m in legal_before if m[2:4] == to and m[:2] != frm and board.get(m[:2]) == piece}
    dis = ""
    if rivals:
        if not any(r[0] == frm[0] for r in rivals):
            dis = frm[0]
        elif not any(r[1] == frm[1] for r in rivals):
            dis = frm[1]
        else:
            dis = frm
    text = sym + dis + ("x" if to in board else "") + to
    if promo:
        text += "=" + display_piece(promo)[0]
    if mate:
        text += "#"
    elif check:
        text += "+"
    return text


def number_line(sans, stm, fullmove):
    """['Gc3','Sc6','Gb4'] -> '1.Gc3 Sc6 2.Gb4' (a Black-first line starts '1...Sc6')."""
    parts = []
    side, num = stm, fullmove
    for i, mv in enumerate(sans):
        if side == "w":
            parts.append(f"{num}.{mv}")
        elif i == 0:
            parts.append(f"{num}...{mv}")
        else:
            parts.append(mv)
        if side == "b":
            num += 1
        side = other_side(side)
    return " ".join(parts)


# ----- move tags --------------------------------------------------------------------------------------
# A move tag: a coloured label you put on a move ("Brilliant!!", "Blunder" ...).  name may be empty (the
# colour alone then marks the move); colour is '#RRGGBB'.
MoveTag = collections.namedtuple("MoveTag", "name colour")
MAX_TAG_NAME = 16
# The preset colours of the Tag Move window, four to a row in the order they sit there:
# (colour name, '#RRGGBB', the tag name that clicking the colour fills in).
TAG_PRESETS = [("Teal", "#1BACA6", "Brilliant!!"), ("Blue", "#4A90D9", "Great!"),
               ("Green", "#7FB93B", "Best Move"), ("Pale Green", "#A4B492", "OK"),
               ("Yellow", "#F2C230", "Inaccuracy"), ("Orange", "#F08C2E", "Mistake?"),
               ("Pale Red", "#E77658", "Miss"), ("Red", "#D64541", "Blunder??"),
               ("Pale Yellow", "#C6BE8D", "Slow"), ("Purple", "#8E5BC6", "Precise!"),
               ("Pink", "#E26CA5", "Interesting"), ("Brown", "#D5A47D", "Theory")]
DEFAULT_TAG_COLOUR = next(hex_colour for name, hex_colour, _label in TAG_PRESETS if name == "Orange")


def clean_tag_name(text):
    """What a tag name may be: one line of text without control characters, single spaces, at most
    MAX_TAG_NAME characters."""
    text = re.sub(r"[\x00-\x08\x0b-\x1f\x7f]", "", text if isinstance(text, str) else "")
    return " ".join(text.split())[:MAX_TAG_NAME].rstrip()


# ---------------------------------------------------------------------------
# Game tree: the move list with variations
#
# Every move is a Node that points straight at its parent and its children (no id lookups needed).
# children[0] is the main continuation, the other children are variations.  The current position is
# just a pointer to one node; the moves from the start are found by walking up the parents.  Undo,
# redo and jumping only move that pointer, so nothing is ever deleted (a move you take back stays
# in the list as a variation as soon as you play something else).
# ---------------------------------------------------------------------------
class Node:
    __slots__ = ("id", "move", "san", "fen", "parent", "children", "ply", "redo", "tag")

    def __init__(self, node_id, move, san, fen, parent):
        self.id = node_id          # unique number, used by the move list to find the node again
        self.move = move           # UCI move that led here (None for the start position)
        self.san = san             # the same move in designer notation, e.g. 'Gc3+'
        self.fen = fen             # engine FEN after the move (None if not known)
        self.parent = parent
        self.children = []
        self.ply = parent.ply + 1 if parent else 0
        self.redo = None           # the child Redo should follow (the one visited last)
        self.tag = None            # a MoveTag, or None

    def child_for(self, move):
        for child in self.children:
            if child.move == move:
                return child
        return None


class GameTree:
    def __init__(self, start_fen=None):
        self.start_fen = start_fen                         # None = the normal start position
        parts = start_fen.split() if start_fen else []
        self.start_stm = parts[1] if len(parts) > 1 else "w"
        try:
            self.start_fullmove = max(1, int(parts[5]))
        except (IndexError, ValueError):
            self.start_fullmove = 1
        self.root = Node(0, None, None, start_fen, None)
        self.nodes = {0: self.root}
        self._next_id = 1

    def add(self, parent, move, san=None, fen=None):
        """The child of `parent` that plays `move`; it is created unless it already exists."""
        child = parent.child_for(move)
        if child is None:
            child = Node(self._next_id, move, san or move, fen, parent)
            self._next_id += 1
            parent.children.append(child)
            self.nodes[child.id] = child
        return child

    def moves(self, node):
        """UCI moves from the start position to `node`."""
        out = []
        while node.parent is not None:
            out.append(node.move)
            node = node.parent
        out.reverse()
        return out

    def visit(self, node):
        """Remember the way to `node` so that Redo walks back down the same line."""
        while node.parent is not None:
            node.parent.redo = node
            node = node.parent

    def redo_child(self, node):
        if node.redo is not None and node.redo in node.children:
            return node.redo
        return node.children[0] if node.children else None

    def main_end(self):
        node = self.root
        while node.children:
            node = node.children[0]
        return node

    def ancestor(self, node, ply):
        while node.ply > ply:
            node = node.parent
        return node

    def stm_after(self, node):
        """Side to move in the position after `node`."""
        return self.start_stm if node.ply % 2 == 0 else other_side(self.start_stm)

    def mover(self, node):
        """Side that played the move `node`."""
        return other_side(self.stm_after(node))

    def fullmove(self, node):
        """Full-move number of the move `node` (1 for the first move of a normal game)."""
        return self.start_fullmove + (node.ply - 1 + (0 if self.start_stm == "w" else 1)) // 2

    def line_level(self, node):
        """How deep in variations the move `node` is: 0 = main line, 1 = a variation of it, 2 = a
        variation of a variation ..."""
        level = 0
        while node.parent is not None:
            if node is not node.parent.children[0]:
                level += 1
            node = node.parent
        return level

    def line_length(self, node):
        """Moves in the line that starts at `node` and follows the main continuation (variations not counted)."""
        count = 0
        while node is not None:
            count += 1
            node = node.children[0] if node.children else None
        return count

    def subtree_size(self, node):
        """`node` and every move after it, variations included."""
        count, stack = 0, [node]
        while stack:
            current = stack.pop()
            count += 1
            stack.extend(current.children)
        return count

    def contains(self, ancestor, node):
        """True if `node` is `ancestor` or comes after it (anywhere below it)."""
        while node is not None:
            if node is ancestor:
                return True
            node = node.parent
        return False

    def delete_from(self, node):
        """Delete the move `node` and everything after it (the whole branch below it, variations included).

        Only the branch goes: the moves BESIDE it (the other children of its parent) stay.  So deleting
        the first move of a variation removes the variation, and deleting a main continuation that has
        variations lets the first of them move up one level (it becomes the new main continuation, or
        the continuation of the variation the deleted move was in).  Returns (the parent, moves removed)."""
        parent = node.parent
        if parent is None:
            raise ValueError("The start position is not a move.")
        parent.children[:] = [child for child in parent.children if child is not node]
        removed, stack = 0, [node]
        while stack:
            gone = stack.pop()
            removed += 1
            self.nodes.pop(gone.id, None)
            stack.extend(gone.children)
        if parent.redo is node:
            parent.redo = None
        return parent, removed


def move_label(tree, node):
    """'14. Gc3' for a White move, '14... Sc6' for a Black one."""
    return f"{tree.fullmove(node)}{'.' if tree.mover(node) == 'w' else '...'} {node.san}"


def delete_moves_text(tree, node, board_moves_back=False):
    """The warning shown before 'Delete Moves' on `node` -> (heading, text).  It says exactly what will
    happen in this tree: how many moves go, whether a variation is touched or removed, and which
    variation (if any) moves up.  `board_moves_back`: the position on the board is among the deleted moves."""
    parent = node.parent
    label = move_label(tree, node)
    level = tree.line_level(node)
    total = tree.subtree_size(node)
    first_of_variation = node is not parent.children[0]
    alternatives = [] if first_of_variation else parent.children[1:]

    def moves(n):
        return "1 move" if n == 1 else f"{n} moves"

    paras = []
    if first_of_variation:
        paras.append(f"{label} is the first move of a variation, so that whole variation ({moves(total)}) "
                     "will be removed. The line it branches from, and every other line, stays as it is.")
    else:
        line_len = tree.line_length(node)
        if line_len == 1:
            paras.append(f"The move {label} will be deleted (it is the last move of its line).")
        else:
            paras.append(f"All moves from and including {label} will be deleted ({moves(line_len)}).")
        extra = total - line_len
        if extra:
            paras.append(f"Variations that branch off those moves go with them ({extra} more move{'' if extra == 1 else 's'}).")
        if level:
            paras.append("This move is inside a variation, so only that variation is affected: the line it "
                         "branches from, and every other line, stays as it is.")
        if alternatives:
            alt = move_label(tree, alternatives[0])
            if level == 0:
                paras.append(f"The variation at the same move number ({alt} ...) is not deleted: it moves up "
                             "to become the main line.")
            else:
                paras.append(f"The variation at the same move number ({alt} ...) is not deleted: it moves up "
                             "one level and takes the place of the deleted moves in this variation.")
            if len(alternatives) > 1:
                paras.append("The other variations at that move number stay variations, beside it.")
    if board_moves_back:
        paras.append(f"The board goes back to the position before {label}.")
    paras.append("This cannot be undone.")
    return f"Delete moves from {label}?", "\n\n".join(paras)


# ----- the move list text -----------------------------------------------------
Seg = collections.namedtuple("Seg", "text node style level")   # style: num, move, paren or plain


def layout_move_list(tree):
    """The move list as a list of Seg pieces (text, the node it stands for, style, indent level).

    Main line in two columns, variations indented below the move they replace:
        1.  Ga3     Ga6
            (1. Gb3 Gb6 2. Ga4
              (2. Gc3))
        2.  Gb4     Gb6"""
    segs = []

    def add(text, node=None, style="plain", level=0):
        if text:
            segs.append(Seg(text, node, style, level))

    def at_line_start():
        return not segs or segs[-1].text.endswith("\n")

    def newline(level=0):
        if not at_line_start():
            add("\n", None, "plain", level)

    def number(num, dots):
        text = f"{num}{dots}"
        return text + " " * max(1, 4 - len(text))

    def variation(first, level):
        newline(level)
        add("(", None, "paren", level)
        node, need_num = first, True

        def tok(text, tok_node=None, style="plain"):
            if segs and segs[-1].text[-1] not in "(\n":
                add(" ", None, "plain", level)
            add(text, tok_node, style, level)

        while node:
            num = tree.fullmove(node)
            if tree.mover(node) == "w":
                tok(f"{num}.", None, "num")
            elif need_num:
                tok(f"{num}...", None, "num")
            tok(node.san, node, "move")
            need_num = False
            parent = node.parent
            alts = parent.children[1:] if node is parent.children[0] else []
            for alt in alts:
                variation(alt, level + 1)
            if alts and node.children:
                newline(level)
                need_num = True
            node = node.children[0] if node.children else None
        add(")", None, "paren", level)

    node, row_white = tree.root, None      # row_white: the White move a row currently ends with
    while node.children:
        child = node.children[0]
        num = tree.fullmove(child)
        if tree.mover(child) == "w":
            newline()
            add(number(num, "."), None, "num")
            add(child.san, child, "move")
            row_white = child.san
        elif row_white is not None:
            add(" " * max(2, 8 - len(row_white)), None, "plain")
            add(child.san, child, "move")
            row_white = None
        else:
            newline()
            add(number(num, "..."), None, "num")
            add(child.san, child, "move")
        alts = node.children[1:]
        for alt in alts:
            variation(alt, 1)
        if alts:
            newline()
            row_white = None
        node = child
    return segs


# ----- PGN ----------------------------------------------------------------------------
PGN_RESULTS = ("1-0", "0-1", "1/2-1/2", "*")


def pgn_movetext(tree):
    """Move text of a PGN: '1. Ga3 Ga6 (1... Gb6 2. Ga4) 2. Gb4', variations in parentheses."""
    def line(first):
        tokens, node, force = [], first, True
        while node:
            num = tree.fullmove(node)
            if tree.mover(node) == "w":
                tokens.append(f"{num}.")
            elif force:
                tokens.append(f"{num}...")
            tokens.append(node.san)
            force = False
            parent = node.parent
            alts = parent.children[1:] if node is parent.children[0] else []
            for alt in alts:
                sub = line(alt)
                sub[0] = "(" + sub[0]
                sub[-1] += ")"
                tokens.extend(sub)
            if alts:
                force = True
            node = node.children[0] if node.children else None
        return tokens
    return line(tree.root.children[0]) if tree.root.children else []


# Move tags are kept in the PGN on lines of their own after the moves, one line per tagged move:
#     %Dragonanga-Tag {"moves": "a2a3 a7a6", "name": "Brilliant!!", "color": "#1BACA6"}
# "moves" is the way to the tagged move (UCI moves from the start), so it also finds moves inside variations.
# A line that starts with % is a comment line in the PGN standard: other programs skip it, and the game
# can still be copied into them as it is.
TAG_LINE = "%Dragonanga-Tag "


def move_tag_lines(tree):
    """The %Dragonanga-Tag lines for every tagged move of the tree, in the order of the move text."""
    lines, stack = [], [tree.root]
    while stack:
        node = stack.pop()
        if node.tag is not None and node.parent is not None:
            lines.append(TAG_LINE + json.dumps(
                {"moves": " ".join(tree.moves(node)), "name": node.tag.name, "color": node.tag.colour},
                ensure_ascii=True))
        stack.extend(reversed(node.children))
    return lines


def read_move_tags(text):
    """The tags in a PGN text (first game only) -> [(moves, MoveTag)].  Lines that are damaged or do not
    make sense are skipped: a tag can never stop a game from opening."""
    found, in_body = [], False
    for raw in text.replace("\ufeff", "").splitlines():
        line = raw.strip()
        if line.startswith("%"):
            if line.startswith(TAG_LINE.strip()):
                try:
                    data = json.loads(line[len(TAG_LINE.strip()):])
                    moves, name, rgb = data["moves"], data["name"], parse_hex_colour(data["color"])
                    if isinstance(moves, str) and isinstance(name, str) and rgb and moves.split():
                        found.append((moves, MoveTag(clean_tag_name(name), to_hex(rgb))))
                except (ValueError, KeyError, TypeError):
                    pass
        elif PGN_TAG.match(raw):
            if in_body:
                break                                # the tags of the next game
        elif line:
            in_body = True
    return found


def apply_move_tags(tree, text):
    """Put the tags of a PGN text on the moves of `tree` (the tags of moves that are not there are dropped)."""
    for moves, tag in read_move_tags(text):
        node = tree.root
        for move in moves.split():
            node = node.child_for(move)
            if node is None:
                break
        else:
            if node is not tree.root:
                node.tag = tag


def tree_to_pgn(tree, result="*", date=None):
    """The whole game as PGN text.  Piece letters are the designer letters (S G E H D Q K F M).
    Move tags follow the moves on %Dragonanga-Tag lines (see above)."""
    tags = [
        ("Event", "Dragonanga Engine Tester game"), ("Site", "?"),
        ("Date", date or datetime.date.today().strftime("%Y.%m.%d")), ("Round", "-"),
        ("White", "?"), ("Black", "?"), ("Result", result), ("Variant", "Dragonanga"),
    ]
    if tree.start_fen:
        tags += [("SetUp", "1"), ("FEN", engine_fen_to_designer(tree.start_fen))]
    out = ['[%s "%s"]' % (k, re.sub(r'(["\\])', r"\\\1", v)) for k, v in tags]   # escape " and \
    out.append("")
    row = ""
    for token in pgn_movetext(tree) + [result]:     # wrap at 80 columns
        if row and len(row) + 1 + len(token) > 80:
            out.append(row)
            row = token
        else:
            row = f"{row} {token}" if row else token
    out.append(row)
    out.extend(move_tag_lines(tree))
    return "\n".join(out) + "\n"


PGN_TAG = re.compile(r'^\s*\[(\w+)\s+"((?:[^"\\]|\\.)*)"\s*\]\s*$')
PGN_TOKEN = re.compile(r"\(|\)|\{[^}]*\}|;[^\n]*|\$\d+|\d+\.+|1-0|0-1|1/2-1/2|\*|[^\s(){};$]+")


def split_pgn(text):
    """First game of a PGN text -> (tag dict, movetext)."""
    tags, body, in_body = {}, [], False
    for raw in text.replace("\ufeff", "").splitlines():
        line = raw.strip()
        if line.startswith("%"):
            continue
        match = PGN_TAG.match(raw)
        if match and not in_body:
            tags[match.group(1)] = re.sub(r'\\(["\\])', r"\1", match.group(2))   # undo \" and \\
        elif match and in_body and body:
            break                                    # the tags of the next game
        elif line:
            in_body = True
            body.append(raw)
    return tags, "\n".join(body)


def pgn_to_tree(text, converter, allow_empty=False):
    """Read the first game of a PGN text into a GameTree.  Raises ValueError with a readable message
    if the text has no moves, a bad FEN tag, an illegal move or unbalanced parentheses.
    allow_empty: a game with no moves is fine as long as it has a position (a FEN tag) - that is how
    an imported position nobody has played on yet is remembered."""
    tags, body = split_pgn(text)
    start_fen = None
    if tags.get("FEN") and tags.get("SetUp", "1") != "0":
        try:
            start_fen, _ = parse_import_fen(tags["FEN"])
        except ValueError as e:
            raise ValueError(f"The FEN tag in the PGN is not usable: {e}")
    tree = GameTree(start_fen)
    cur, stack, played = tree.root, [], 0
    for match in PGN_TOKEN.finditer(body):
        tok = match.group(0)
        if tok == "(":
            if cur.parent is None:
                raise ValueError("A variation '(' appears before the first move.")
            stack.append(cur)
            cur = cur.parent
        elif tok == ")":
            if not stack:
                raise ValueError("Unbalanced ')' in the move text.")
            cur = stack.pop()
        elif tok in PGN_RESULTS:
            if not stack:
                break
        elif tok[0] in "{;$" or re.match(r"^\d+\.+$", tok):
            continue                                  # comment, NAG or move number
        else:
            before = tree.moves(cur)
            try:
                uci = converter.parse_san(start_fen, before, tok)
            except ValueError:
                raise ValueError(f"The move {tok!r} (ply {len(before) + 1}) is not legal in that position.")
            san, fen = converter.san_move(start_fen, before, uci)
            cur = tree.add(cur, uci, san, fen)
            played += 1
    if stack:
        raise ValueError("A variation '(' is never closed.")
    if not played and not (allow_empty and start_fen):
        raise ValueError("No moves found in the PGN.")
    apply_move_tags(tree, text)
    return tree


class Annotations:
    """Arrows and circles drawn with the right mouse button."""

    def __init__(self):
        self.arrows = []   # (from_sq, to_sq, brush)
        self.circles = []  # (sq, brush)
        self.drag_from = None
        self.drag_to = None
        self.drag_brush = "green"

    @staticmethod
    def _toggle(items, key, brush):
        for i, item in enumerate(items):
            if item[:-1] == key:
                if item[-1] == brush:
                    del items[i]            # same shape, same colour -> remove
                else:
                    items[i] = key + (brush,)  # same shape, new colour -> recolour
                return
        items.append(key + (brush,))

    def begin(self, sq, brush):
        self.drag_from, self.drag_to, self.drag_brush = sq, sq, brush

    def update(self, sq):
        if self.drag_from is not None:
            self.drag_to = sq

    def finish(self, sq):
        """Mouse released on `sq` (None = off the board, which cancels)."""
        start, brush = self.drag_from, self.drag_brush
        self.drag_from = self.drag_to = None
        if start is None or sq is None:
            return
        if sq == start:
            self._toggle(self.circles, (sq,), brush)
        else:
            self._toggle(self.arrows, (start, sq), brush)

    def clear(self):
        """Remove everything; returns True if something was removed."""
        changed = bool(self.arrows or self.circles)
        self.arrows, self.circles = [], []
        return changed


# ---------------------------------------------------------------------------
# Drawing (only needs a cairo context)
# ---------------------------------------------------------------------------
def _centre(name, flipped, sq):
    r, c = sq_to_screen(name, flipped)
    return (c + 0.5) * sq, (r + 0.5) * sq


PROMO_HINT_ALPHA = 0.35   # the faded piece shown on the square when the suggested move is a promotion


def grid_piece(grid, name):
    """The piece on a square name ("e4") of the FEN grid (rank 8 first), "" if it is empty."""
    return grid[8 - int(name[1:])][ord(name[0]) - 97]


DOT_RADIUS = 0.18      # of a square: the legal-move dot
X_EXTRA = 0.05         # the capture X reaches this much further than the dot
X_WIDTH = 0.14         # thickness of the X's strokes, of a square: heavy, like the dot


def draw_target_mark(cr, sq, cx, cy, rgba, capture):
    """A legal-move mark in the middle of a square: a dot, or - where the move captures - a heavy X."""
    cr.set_source_rgba(*rgba)
    if not capture:
        cr.arc(cx, cy, sq * DOT_RADIUS, 0, 6.283)
        cr.fill()
        return
    tip = sq * (DOT_RADIUS + X_EXTRA)             # the farthest corner of the X from the centre
    width = sq * X_WIDTH
    arm = math.sqrt(tip * tip - (width / 2.0) ** 2) / math.sqrt(2.0)   # per axis, to the middle of an end
    cr.set_line_width(width)
    cr.set_line_cap(cairo.LINE_CAP_BUTT)
    cr.move_to(cx - arm, cy - arm)                # both strokes are ONE path, so where they cross the
    cr.line_to(cx + arm, cy + arm)                # colour is not laid on twice
    cr.move_to(cx - arm, cy + arm)
    cr.line_to(cx + arm, cy - arm)
    cr.stroke()


TAG_WASH_ALPHA = 0.60      # a tagged move's two squares are washed with the tag colour this strongly
TAG_TEXT_FLIP = 0.45       # tag colours brighter than this get dark lettering, the rest white


def tag_wash(colour_hex):
    """The see-through colour (r, g, b, alpha) laid over the two squares of a tagged move."""
    return hex_to_unit(colour_hex) + (TAG_WASH_ALPHA,)


def draw_move_tag(cr, sq, x, y, name, colour_hex):
    """The label of a tagged move, in the top right corner of the square whose top-left corner is (x, y):
    a pill in the tag colour with a little gloss, a white edge with a dark rim outside it, and a soft
    shadow, so it stands out on any board colour.  It stays inside the square: a long name is set
    smaller and, if that is not enough, cut short with an ellipsis."""
    if not name:
        return
    base = hex_to_unit(colour_hex)
    inset = max(2.0, sq * 0.045)
    pad_x, pad_y = max(3.0, sq * 0.055), max(1.5, sq * 0.03)
    room = sq - 2 * inset - 2 * pad_x
    cr.select_font_face("Sans", cairo.FONT_SLANT_NORMAL, cairo.FONT_WEIGHT_BOLD)

    def width(text, size):
        cr.set_font_size(size)
        return cr.text_extents(text).x_advance

    size = max(7.0, sq * 0.115)
    text = name
    if width(text, size) > room:
        size = max(6.0, sq * 0.07, size * room / width(text, size))
        if width(text, size) > room:                              # still too wide: cut it short, with "..."
            while len(text) > 1 and width(text + "\u2026", size) > room:
                text = text[:-1].rstrip()
            text += "\u2026"
    cr.set_font_size(size)
    ref = cr.text_extents("Hg")                                   # the height of the letters, whatever the name
    text_w = cr.text_extents(text).x_advance
    w, h = text_w + 2 * pad_x, ref.height + 2 * pad_y
    x1, y0 = x + sq - inset, y + inset
    x0 = x1 - w
    radius = h * 0.45
    edge = max(1.4, sq * 0.022)

    for grow, dy, alpha in ((1.0, max(1.2, sq * 0.03), 0.16), (0.0, max(1.0, sq * 0.02), 0.26)):   # shadow
        rounded_rect(cr, x0 - grow, y0 + dy - grow, w + 2 * grow, h + 2 * grow, radius + grow)
        cr.set_source_rgba(0.0, 0.0, 0.0, alpha)
        cr.fill()
    rounded_rect(cr, x0, y0, w, h, radius)                        # dark rim, just outside the white edge
    cr.set_source_rgba(0.0, 0.0, 0.0, 0.38)
    cr.set_line_width(edge + 2.0)
    cr.stroke()
    rounded_rect(cr, x0, y0, w, h, radius)                        # the body: lighter at the top, darker below
    body = cairo.LinearGradient(0, y0, 0, y0 + h)
    body.add_color_stop_rgb(0.0, *_mix(base, (1.0, 1.0, 1.0), 0.30))
    body.add_color_stop_rgb(0.5, *base)
    body.add_color_stop_rgb(1.0, *_mix(base, (0.0, 0.0, 0.0), 0.20))
    cr.set_source(body)
    cr.fill_preserve()
    cr.save()                                                     # a faint gloss on the upper half
    cr.clip()
    cr.set_source_rgba(1.0, 1.0, 1.0, 0.14)
    cr.rectangle(x0, y0, w, h / 2.0)
    cr.fill()
    cr.restore()
    rounded_rect(cr, x0, y0, w, h, radius)                        # the white edge
    cr.set_source_rgba(1.0, 1.0, 1.0, 0.96)
    cr.set_line_width(edge)
    cr.stroke()

    light_text = relative_luminance(base) < TAG_TEXT_FLIP
    tx = x0 + pad_x - cr.text_extents(text).x_bearing
    ty = y0 + h / 2.0 - ref.y_bearing - ref.height / 2.0
    cr.set_font_size(size)
    shade = max(0.6, sq * 0.012)
    cr.set_source_rgba(*((0.0, 0.0, 0.0, 0.42) if light_text else (1.0, 1.0, 1.0, 0.40)))
    cr.move_to(tx, ty + shade)
    cr.show_text(text)
    cr.set_source_rgb(*((1.0, 1.0, 1.0) if light_text else (0.07, 0.07, 0.07)))
    cr.move_to(tx, ty)
    cr.show_text(text)


def draw_arrow(cr, sq, frm, to, flipped, rgb, alpha=0.8):
    x1, y1 = _centre(frm, flipped, sq)
    x2, y2 = _centre(to, flipped, sq)
    dx, dy = x2 - x1, y2 - y1
    dist = math.hypot(dx, dy)
    if dist < 1e-6:
        return
    ux, uy = dx / dist, dy / dist
    px, py = -uy, ux
    sx, sy = x1 + ux * sq * 0.18, y1 + uy * sq * 0.18  # shaft start, just off the centre
    tx, ty = x2 - ux * sq * 0.12, y2 - uy * sq * 0.12  # tip, just short of the centre
    length = math.hypot(tx - sx, ty - sy)
    head_len = min(sq * 0.42, length * 0.8)
    head_half = sq * 0.26
    shaft_half = sq * 0.085
    bx, by = tx - ux * head_len, ty - uy * head_len    # where the head begins
    cr.set_source_rgba(rgb[0], rgb[1], rgb[2], alpha)
    cr.move_to(sx + px * shaft_half, sy + py * shaft_half)
    cr.line_to(bx + px * shaft_half, by + py * shaft_half)
    cr.line_to(bx + px * head_half, by + py * head_half)
    cr.line_to(tx, ty)
    cr.line_to(bx - px * head_half, by - py * head_half)
    cr.line_to(bx - px * shaft_half, by - py * shaft_half)
    cr.line_to(sx - px * shaft_half, sy - py * shaft_half)
    cr.close_path()
    cr.fill()


def draw_circle(cr, sq, name, flipped, rgb, alpha=0.8):
    cx, cy = _centre(name, flipped, sq)
    cr.set_source_rgba(rgb[0], rgb[1], rgb[2], alpha)
    cr.set_line_width(sq * 0.06)
    cr.new_sub_path()
    cr.arc(cx, cy, sq * 0.45, 0, 6.283185307)
    cr.stroke()


def draw_piece(cr, piece, x, y, sq, images=None, alpha=1.0):
    """Draw one piece (engine letter, upper case = White) in the square whose top-left corner is (x, y):
    a picture from the chosen set, or the built-in token.  alpha < 1 draws it see-through (the whole piece
    as one shape, so its parts do not show through each other)."""
    if alpha < 1.0:
        cr.push_group()
        draw_piece(cr, piece, x, y, sq, images)
        cr.pop_group_to_source()
        cr.paint_with_alpha(max(0.0, alpha))
        return
    picture = images.get(piece, sq * PIECE_IMAGE_SCALE) if (piece and images) else None
    if picture is not None:
        side = picture.get_width()
        cr.set_source_surface(picture, x + (sq - side) / 2.0, y + (sq - side) / 2.0)
        cr.paint()
    elif piece:
        is_white = piece.isupper()
        cx, cy = x + sq / 2.0, y + sq / 2.0
        cr.select_font_face("Sans", cairo.FONT_SLANT_NORMAL, cairo.FONT_WEIGHT_BOLD)

        if is_white:
            cr.set_source_rgb(0.98, 0.98, 0.96)
        else:
            cr.set_source_rgb(0.16, 0.16, 0.18)
        cr.new_sub_path()
        cr.arc(cx, cy, sq * 0.39, 0, 6.283)
        cr.fill_preserve()

        cr.set_line_width(2.2)
        if is_white:
            cr.set_source_rgb(0.20, 0.20, 0.20)
        else:
            cr.set_source_rgb(0.85, 0.85, 0.85)
        cr.stroke()

        sym, pname = display_piece(piece)

        # Big piece symbol
        cr.set_font_size(sq * 0.38)
        ext = cr.text_extents(sym)
        if is_white:
            cr.set_source_rgb(0.10, 0.10, 0.10)
        else:
            cr.set_source_rgb(0.96, 0.96, 0.96)
        cr.move_to(cx - ext.width / 2 - ext.x_bearing, cy - ext.height / 2 - ext.y_bearing - sq * 0.06)
        cr.show_text(sym)

        # Name underneath, shrunk if needed so it stays inside the disc
        font = sq * 0.13
        cr.set_font_size(font)
        sext = cr.text_extents(pname)
        max_w = sq * 0.60
        if sext.width > max_w:
            font *= max_w / sext.width
            cr.set_font_size(font)
            sext = cr.text_extents(pname)
        cr.move_to(cx - sext.width / 2 - sext.x_bearing, cy + sq * 0.23)
        cr.show_text(pname)


def draw_board(cr, size, grid, flipped, selected_sq, targets, last_move, notes, best_move, images=None,
               colours=None, move_tag=None):
    """The board.  move_tag: the MoveTag of the move that was just played (last_move), if it has one: its
    colour then washes the move's two squares instead of the usual highlight, and its name is written in
    the corner of the square the piece went to."""
    colours = colours or CLASSIC_COLOURS
    sq = size / 8.0
    cr.select_font_face("Sans", cairo.FONT_SLANT_NORMAL, cairo.FONT_WEIGHT_BOLD)

    for r in range(8):
        for c in range(8):
            name = screen_to_sq(r, c, flipped)
            br, bc = (7 - r, 7 - c) if flipped else (r, c)  # index into the FEN grid
            light = (r + c) % 2 == 0
            cr.set_source_rgb(*(colours["light"] if light else colours["dark"]))
            cr.rectangle(c * sq, r * sq, sq, sq)
            cr.fill()
            if name == selected_sq:                          # a wash over the square: works on any colours
                cr.set_source_rgba(*colours["select"])
            elif last_move and name in (last_move[:2], last_move[2:4]):
                cr.set_source_rgba(*(tag_wash(move_tag.colour) if move_tag else colours["mark"]))
            if name == selected_sq or (last_move and name in (last_move[:2], last_move[2:4])):
                cr.rectangle(c * sq, r * sq, sq, sq)
                cr.fill()

            # Coordinate labels (follow the board orientation)
            cr.set_source_rgb(*colours["letters_on_light" if light else "letters_on_dark"])
            if c == 0:
                cr.set_font_size(sq * 0.16)
                cr.move_to(c * sq + 3, r * sq + sq * 0.20)
                cr.show_text(name[1])
            if r == 7:
                cr.set_font_size(sq * 0.16)
                cr.move_to((c + 1) * sq - sq * 0.20, (r + 1) * sq - 4)
                cr.show_text(name[0])

            # Piece: a picture from the chosen set, or the built-in token
            draw_piece(cr, grid[br][bc], c * sq, r * sq, sq, images)

    # Legal-move marks go on top of the pieces: a dot, or an X on a square where the move captures
    for r in range(8):
        for c in range(8):
            name = screen_to_sq(r, c, flipped)
            if name in targets:
                br, bc = (7 - r, 7 - c) if flipped else (r, c)
                draw_target_mark(cr, sq, (c + 0.5) * sq, (r + 0.5) * sq, colours["dot"], bool(grid[br][bc]))

    # Overlays: circles, user arrows, engine best move, live preview while dragging
    for name, brush in notes.circles:
        draw_circle(cr, sq, name, flipped, BRUSHES[brush])
    for frm, to, brush in notes.arrows:
        draw_arrow(cr, sq, frm, to, flipped, BRUSHES[brush])
    if best_move and len(best_move) >= 4:
        draw_arrow(cr, sq, best_move[:2], best_move[2:4], flipped, BEST_COLOR, 0.85)
        if len(best_move) > 4:                       # a promotion: show what to promote to, faded, on its square
            mover = grid_piece(grid, best_move[:2])
            if mover:
                promoted = best_move[4:5].upper() if mover.isupper() else best_move[4:5].lower()
                cx, cy = _centre(best_move[2:4], flipped, sq)
                draw_piece(cr, promoted, cx - sq / 2.0, cy - sq / 2.0, sq, images, PROMO_HINT_ALPHA)
    if notes.drag_from is not None and notes.drag_to is not None:
        rgb = BRUSHES[notes.drag_brush]
        if notes.drag_to == notes.drag_from:
            draw_circle(cr, sq, notes.drag_from, flipped, rgb, 0.5)
        else:
            draw_arrow(cr, sq, notes.drag_from, notes.drag_to, flipped, rgb, 0.55)
    if move_tag and move_tag.name and last_move and len(last_move) >= 4:      # on top of everything
        row, col = sq_to_screen(last_move[2:4], flipped)
        draw_move_tag(cr, sq, col * sq, row * sq, move_tag.name, move_tag.colour)


# ---------------------------------------------------------------------------
# Engine
# ---------------------------------------------------------------------------
def draw_eval_bar(cr, width, height, white_share, theme=None):
    """The evaluation bar: White's share is the light part on the left, Black's the dark part."""
    theme = theme or THEMES[DEFAULT_THEME]
    r = min(height / 2.0, 8.0)
    x, y, w, h = 0.5, 0.5, width - 1.0, height - 1.0

    def outline():
        cr.new_sub_path()
        cr.arc(x + w - r, y + r, r, -math.pi / 2, 0)
        cr.arc(x + w - r, y + h - r, r, 0, math.pi / 2)
        cr.arc(x + r, y + h - r, r, math.pi / 2, math.pi)
        cr.arc(x + r, y + r, r, math.pi, 3 * math.pi / 2)
        cr.close_path()

    cr.save()
    outline()
    cr.clip()
    cr.set_source_rgb(*theme["bar_dark"])
    cr.paint()
    cr.set_source_rgb(*theme["bar_white"])
    cr.rectangle(0, 0, width * max(0.0, min(1.0, white_share)), height)
    cr.fill()
    cr.set_source_rgba(*theme["bar_mark"])           # thin mark at 0.00
    cr.rectangle(width / 2.0 - 0.5, 0, 1, height)
    cr.fill()
    cr.restore()
    outline()
    cr.set_source_rgb(*theme["bar_edge"])
    cr.set_line_width(1)
    cr.stroke()


# ----- small pictures used by the Visual Settings window ------------------------------------------
def rounded_rect(cr, x, y, w, h, r):
    r = max(0.0, min(r, w / 2.0, h / 2.0))
    cr.new_sub_path()
    cr.arc(x + w - r, y + r, r, -math.pi / 2, 0)
    cr.arc(x + w - r, y + h - r, r, 0, math.pi / 2)
    cr.arc(x + r, y + h - r, r, math.pi / 2, math.pi)
    cr.arc(x + r, y + r, r, math.pi, 3 * math.pi / 2)
    cr.close_path()


def draw_swatch(cr, width, height, rgb):
    """A colour box with a thin edge (rgb 0..1); the clickable boxes of the Custom board colours."""
    rounded_rect(cr, 0.5, 0.5, width - 1, height - 1, 4)
    cr.set_source_rgb(*rgb)
    cr.fill_preserve()
    cr.set_source_rgba(0.0, 0.0, 0.0, 0.45)
    cr.set_line_width(1)
    cr.stroke()


def draw_checker(cr, size, light, dark, mark=None, dot=None):
    """Four squares, light and dark like the corner of a board: the board colour preview.  With `mark` (the
    highlight, r, g, b, alpha) and `dot` (the marker colour) it also shows those: the highlight on the top
    left square, a dot and an X (a capture) on the two dark ones."""
    half = size / 2.0
    for row in range(2):
        for col in range(2):
            cr.set_source_rgb(*(light if (row + col) % 2 == 0 else dark))
            cr.rectangle(col * half, row * half, half, half)
            cr.fill()
    if mark is not None:
        cr.set_source_rgba(*mark)
        cr.rectangle(0, 0, half, half)
        cr.fill()
    if dot is not None:
        draw_target_mark(cr, half, 0.5 * half, 1.5 * half, dot, False)
        draw_target_mark(cr, half, 1.5 * half, 0.5 * half, dot, True)
    rounded_rect(cr, 0.5, 0.5, size - 1, size - 1, 3)
    cr.set_source_rgba(0.0, 0.0, 0.0, 0.45)
    cr.set_line_width(1)
    cr.stroke()


def draw_piece_preview(cr, size, colours, images=None, piece="D"):
    """A White Dragon on one dark square of the chosen board colours, drawn with the chosen pieces."""
    rounded_rect(cr, 0.5, 0.5, size - 1, size - 1, 4)
    cr.set_source_rgb(*colours["dark"])
    cr.fill_preserve()
    cr.set_source_rgba(0.0, 0.0, 0.0, 0.45)
    cr.set_line_width(1)
    cr.stroke()
    draw_piece(cr, piece.upper(), 0, 0, size, images)


def draw_tag_preview(cr, size, colours, images, tag):
    """What a tag looks like on the board: one dark square washed in the tag colour, a White Soldier on it
    and the tag's label in the corner.  `tag` is a MoveTag."""
    cr.save()
    rounded_rect(cr, 0.5, 0.5, size - 1, size - 1, 4)
    cr.clip()
    cr.set_source_rgb(*colours["dark"])
    cr.paint()
    cr.set_source_rgba(*tag_wash(tag.colour))
    cr.paint()
    draw_piece(cr, "P", 0, 0, size, images)
    draw_move_tag(cr, size, 0, 0, tag.name, tag.colour)
    cr.restore()
    rounded_rect(cr, 0.5, 0.5, size - 1, size - 1, 4)
    cr.set_source_rgba(0.0, 0.0, 0.0, 0.45)
    cr.set_line_width(1)
    cr.stroke()


def draw_sv_square(cr, width, height, hue, sat, val):
    """The colour picker's square: saturation grows to the right, brightness upwards."""
    cr.set_source_rgb(*colorsys.hsv_to_rgb(hue, 1.0, 1.0))
    cr.rectangle(0, 0, width, height)
    cr.fill()
    across = cairo.LinearGradient(0, 0, width, 0)
    across.add_color_stop_rgba(0.0, 1, 1, 1, 1)
    across.add_color_stop_rgba(1.0, 1, 1, 1, 0)
    cr.set_source(across)
    cr.rectangle(0, 0, width, height)
    cr.fill()
    down = cairo.LinearGradient(0, 0, 0, height)
    down.add_color_stop_rgba(0.0, 0, 0, 0, 0)
    down.add_color_stop_rgba(1.0, 0, 0, 0, 1)
    cr.set_source(down)
    cr.rectangle(0, 0, width, height)
    cr.fill()
    cx, cy = sat * width, (1.0 - val) * height          # the ring that marks the chosen colour
    cr.set_line_width(3.0)
    cr.set_source_rgba(0, 0, 0, 0.6)
    cr.new_sub_path()
    cr.arc(cx, cy, 6.0, 0, 6.283185307)
    cr.stroke()
    cr.set_line_width(1.5)
    cr.set_source_rgb(1, 1, 1)
    cr.new_sub_path()
    cr.arc(cx, cy, 6.0, 0, 6.283185307)
    cr.stroke()


def draw_hue_strip(cr, width, height, hue):
    """The rainbow bar under the square, with a handle at the chosen hue."""
    rainbow = cairo.LinearGradient(0, 0, width, 0)
    for i in range(7):
        rainbow.add_color_stop_rgb(i / 6.0, *colorsys.hsv_to_rgb(i / 6.0 if i < 6 else 0.0, 1.0, 1.0))
    cr.set_source(rainbow)
    cr.rectangle(0, 0, width, height)
    cr.fill()
    x = max(2.0, min(width - 2.0, hue * width))
    cr.set_source_rgba(0, 0, 0, 0.6)
    cr.rectangle(x - 3.5, 0, 7, height)
    cr.fill()
    cr.set_source_rgb(1, 1, 1)
    cr.rectangle(x - 2, 1, 4, height - 2)
    cr.fill()


def _mix(a, b, t):
    return tuple(a[i] + (b[i] - a[i]) * t for i in range(len(a)))


def draw_moon(cr, cx, cy, r, colour, cut_colour):
    """A crescent: a disc with a second disc in the background colour taken out of it."""
    cr.set_source_rgb(*colour)
    cr.new_sub_path()
    cr.arc(cx, cy, r, 0, 6.283185307)
    cr.fill()
    cr.set_source_rgb(*cut_colour)
    cr.new_sub_path()
    cr.arc(cx + r * 0.55, cy - r * 0.35, r * 0.82, 0, 6.283185307)
    cr.fill()


def draw_sun(cr, cx, cy, r, colour):
    cr.set_source_rgb(*colour)
    cr.new_sub_path()
    cr.arc(cx, cy, r * 0.55, 0, 6.283185307)
    cr.fill()
    cr.set_line_width(max(1.2, r * 0.2))
    for i in range(8):
        a = i * math.pi / 4
        cr.move_to(cx + math.cos(a) * r * 0.8, cy + math.sin(a) * r * 0.8)
        cr.line_to(cx + math.cos(a) * r * 1.15, cy + math.sin(a) * r * 1.15)
        cr.stroke()


def draw_theme_switch(cr, width, height, pos):
    """The Light / Dark switch.  pos 0 = Dark (the knob on the moon, left), 1 = Light (the sun, right);
    values in between are the knob sliding."""
    night, day = (0.16, 0.20, 0.31), (0.58, 0.80, 0.94)
    track = _mix(night, day, pos)
    rounded_rect(cr, 0.5, 0.5, width - 1, height - 1, (height - 1) / 2.0)
    cr.set_source_rgb(*track)
    cr.fill_preserve()
    cr.set_source_rgba(0.0, 0.0, 0.0, 0.45)
    cr.set_line_width(1)
    cr.stroke()

    margin = height / 2.0
    left, right = margin, width - margin
    icon = height * 0.24
    draw_moon(cr, left, height / 2.0, icon, _mix((0.95, 0.95, 0.85), (0.30, 0.36, 0.52), pos), track)
    draw_sun(cr, right, height / 2.0, icon, _mix((1.0, 0.85, 0.35), (0.98, 0.62, 0.10), pos))

    knob = _mix((0.88, 0.90, 0.95), (1.0, 1.0, 1.0), pos)
    kx = left + (right - left) * pos
    cr.set_source_rgba(0.0, 0.0, 0.0, 0.25)                    # a soft shadow
    cr.new_sub_path()
    cr.arc(kx, height / 2.0 + 1.0, height * 0.40, 0, 6.283185307)
    cr.fill()
    cr.set_source_rgb(*knob)
    cr.new_sub_path()
    cr.arc(kx, height / 2.0, height * 0.40, 0, 6.283185307)
    cr.fill()
    if pos < 0.5:                                              # the knob carries the mode's picture
        draw_moon(cr, kx, height / 2.0, icon, (0.16, 0.20, 0.31), knob)
    else:
        draw_sun(cr, kx, height / 2.0, icon, (0.98, 0.62, 0.10))


def set_process_frozen(proc, frozen):
    """Freeze / unfreeze a child process: it uses no CPU while frozen and carries on exactly where it was.
    Windows: NtSuspendProcess / NtResumeProcess (what Process Explorer and psutil use); elsewhere SIGSTOP /
    SIGCONT.  Returns True if it worked."""
    try:
        if os.name == "nt":
            import ctypes
            from ctypes import wintypes
            call = getattr(ctypes.WinDLL("ntdll"), "NtSuspendProcess" if frozen else "NtResumeProcess")
            call.argtypes = [wintypes.HANDLE]
            call.restype = ctypes.c_long
            return call(int(proc._handle)) == 0          # an NTSTATUS: 0 = success
        os.kill(proc.pid, signal.SIGSTOP if frozen else signal.SIGCONT)
        return True
    except Exception:
        return False


class UCIEngine:
    def __init__(self, exe_path):
        self.proc = subprocess.Popen(
            [exe_path],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            universal_newlines=True,
            bufsize=1,
            creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0),  # Windows: no black console flashing up
        )
        self.lock = threading.Lock()        # one conversation with the engine at a time
        self._wlock = threading.Lock()      # keeps single commands from interleaving
        self._stop_lock = threading.Lock()  # guards _active_cancel
        self._active_cancel = None          # cancel token of the search that is running now
        self.sent_options = {}              # options set through search(options=...), to send changes only
        self.frozen = False                 # True while the process is suspended (the Pause button)
        self.send("uci")
        self.wait_for("uciok")
        self.send("setoption name UCI_Variant value dragonanga")
        self.wait_ready()

    def send(self, cmd):
        with self._wlock:
            self.proc.stdin.write(cmd + "\n")
            self.proc.stdin.flush()

    def freeze(self):
        """Suspend the engine process: no CPU, memory and search kept.  True if it is frozen now."""
        if not self.frozen and set_process_frozen(self.proc, True):
            self.frozen = True
        return self.frozen

    def unfreeze(self):
        """Let a frozen engine carry on.  True if it is running (again)."""
        if self.frozen and set_process_frozen(self.proc, False):
            self.frozen = False
        return not self.frozen

    def close(self):
        self.unfreeze()                  # a frozen engine could not hear "quit"
        try:
            self.send("quit")
        except Exception:
            pass
        try:
            self.proc.terminate()
        except Exception:
            pass
        try:
            self.proc.stdin.close()      # nothing left to flush into the dead pipe
        except Exception:
            pass

    def wait_for(self, token):
        lines = []
        while True:
            line = self.proc.stdout.readline()
            if not line:
                break
            line = line.strip()
            lines.append(line)
            if line.startswith(token):
                break
        return lines

    def wait_ready(self):
        self.send("isready")
        return self.wait_for("readyok")

    def new_game(self):
        with self.lock:
            self.send("ucinewgame")
            self.wait_ready()

    def get_state(self, moves, start_fen=None, quiet=False):
        """Ask Fairy-Stockfish for the current FEN, exact legal moves and whether the
        side to move is in check.  start_fen=None means the normal start position."""
        with self.lock:
            self.send(position_cmd(start_fen, moves))
            self.send("d")
            d_lines = self.wait_ready()

            fen = ""
            checkers = ""
            for line in d_lines:
                if line.startswith("Fen:"):
                    fen = line.split("Fen:", 1)[1].strip()
                elif line.startswith("Checkers:"):
                    checkers = line.split("Checkers:", 1)[1].strip()

            self.send("go perft 1")
            # Wait for the background worker thread to finish printing all moves
            perft_lines = self.wait_for("Nodes searched:")
            self.wait_ready()

            legal_moves = []
            for line in perft_lines:
                m = re.match(r"^([a-h][1-8][a-h][1-8][a-zA-Z]?)\s*:", line)
                if m:
                    legal_moves.append(m.group(1))

            if not quiet:
                print(f"[ENGINE STATE] FEN: {fen} | Legal Moves: {len(legal_moves)} | Checkers: '{checkers}'")
            return fen, legal_moves, bool(checkers)

    def search(self, moves, movetime_ms, info_callback, cancel=None, multipv=1, start_fen=None,
               skill=FULL_SKILL, depth=None, options=None):
        """Run an engine search and return bestmove.

        movetime_ms=None means 'go infinite' (background analysis); it only ends
        when request_stop(cancel) is called.  If `cancel` is already set by the
        time this search gets its turn, nothing is run.
        skill / depth handicap the search (see STRENGTH_LEVELS); every search sets the skill
        explicitly, so analysis always runs at full strength.
        options: extra engine options ({"Threads": 2, "Hash": 128}); an option is only sent when its
        value is different from the last one sent, because changing Threads / Hash is expensive.
        """
        with self.lock:
            if cancel is not None and cancel.is_set():
                return None
            changed = False
            for name, value in (options or {}).items():
                if self.sent_options.get(name) != value:
                    self.send(f"setoption name {name} value {value}")
                    self.sent_options[name] = value
                    changed = True
            if changed:
                self.wait_ready()
            self.send(f"setoption name MultiPV value {multipv}")
            self.send(f"setoption name Skill Level value {skill}")
            self.send(position_cmd(start_fen, moves))
            go = "go infinite" if movetime_ms is None else f"go movetime {movetime_ms}"
            if depth and movetime_ms is not None:
                go += f" depth {depth}"
            self.send(go)
            with self._stop_lock:
                self._active_cancel = cancel
                if cancel is not None and cancel.is_set():
                    self.send("stop")  # stop was requested while we were starting up

            bestmove = None
            while True:
                line = self.proc.stdout.readline()
                if not line:
                    break
                line = line.strip()
                if line.startswith("info ") and "score " in line:
                    info_callback(line)
                elif line.startswith("bestmove"):
                    parts = line.split()
                    bestmove = parts[1] if len(parts) > 1 else None
                    break
            with self._stop_lock:
                self._active_cancel = None
            return bestmove

    def request_stop(self, cancel):
        """Ask the search that owns `cancel` to finish (safe from any thread)."""
        cancel.set()
        with self._stop_lock:
            if self._active_cancel is cancel:
                self.send("stop")


class NotationConverter:
    """Writes engine moves in designer notation.

    Disambiguation ('Ebd4' vs 'Efd4') and check/mate marks need the legal moves of
    every position along a line, so a second engine process is used purely as a rules
    oracle (the search engine is busy searching).  Results are cached."""

    CACHE_LIMIT = 4000

    def __init__(self, oracle):
        self.oracle = oracle
        self.cache = {}

    def state(self, start_fen, moves):
        key = (start_fen, tuple(moves))
        hit = self.cache.get(key)
        if hit is None:
            hit = self.oracle.get_state(list(moves), start_fen, quiet=True)
            if not hit[0]:
                raise RuntimeError("the rules engine returned no position")
            if len(self.cache) >= self.CACHE_LIMIT:
                self.cache.clear()
            self.cache[key] = hit
        return hit

    def san_move(self, start_fen, moves, uci):
        """Designer notation of `uci` played after `moves`, with + / # marks -> (san, fen after)."""
        fen, legal, _ = self.state(start_fen, moves)
        nfen, nlegal, nchk = self.state(start_fen, list(moves) + [uci])
        san = designer_move(fen_to_board(fen), legal, uci, check=nchk, mate=nchk and not nlegal)
        return san, nfen

    def parse_san(self, start_fen, moves, token):
        """UCI move for a designer-notation token ('Gc3', 'Exd4+', ...) in the position after `moves`.
        Check marks and !? are ignored; plain engine moves ('c2c3') are accepted too."""
        fen, legal, _ = self.state(start_fen, moves)
        board = fen_to_board(fen)
        clean = re.sub(r"[+#!?]+$", "", token)
        table = {designer_move(board, legal, m): m for m in legal}
        if clean in table:
            return table[clean]
        loose = [m for san, m in table.items() if san.lower() == clean.lower()]
        if len(loose) == 1:
            return loose[0]
        if clean in legal:
            return clean
        raise ValueError(f"{token!r} is not a legal move here")

    def convert(self, start_fen, base_moves, pv, should_stop=lambda: False):
        """UCI moves `pv`, played from the position after `base_moves`, -> list of designer
        notation strings.  Returns None if should_stop() became true; raises on illegal moves."""
        moves = list(base_moves)
        fen, legal, _ = self.state(start_fen, moves)
        sans = []
        for mv in pv:
            if should_stop():
                return None
            if mv not in legal:
                raise ValueError(f"{mv} is not a legal move in {fen}")
            board = fen_to_board(fen)
            moves.append(mv)
            next_fen, next_legal, next_check = self.state(start_fen, moves)
            sans.append(designer_move(board, legal, mv, check=next_check, mate=next_check and not next_legal))
            fen, legal = next_fen, next_legal
        return sans


class InfoPump:
    """Receives raw engine 'info' lines on the search thread and, on its own thread,
    converts the principal variations to designer notation at most ~8 times a second,
    then hands the finished results to `publish` (a list of dicts sorted by line number)."""

    def __init__(self, converter, start_fen, moves, stm, fullmove, cancel, publish, max_lines, interval=0.15,
                 need_text=lambda: True):
        self.converter, self.start_fen, self.moves = converter, start_fen, moves
        self.need_text = need_text      # False while the lines are hidden: only scores and moves are needed
        self.stm, self.fullmove = stm, fullmove
        self.cancel, self.publish = cancel, publish
        self.max_lines, self.interval = max_lines, interval
        self.latest = {}
        self.lock = threading.Lock()
        self.wake = threading.Event()
        self.done = threading.Event()

    def start(self):
        threading.Thread(target=self._run, daemon=True).start()

    def close(self):
        self.done.set()
        self.wake.set()

    def feed(self, line):
        info = parse_info_line(line, self.stm)
        if info is None or info["multipv"] > self.max_lines:
            return
        with self.lock:
            self.latest[info["multipv"]] = info
        self.wake.set()

    def _stopped(self):
        return self.done.is_set() or self.cancel.is_set()

    def _text(self, info):
        pv = info["pv"][:MAX_PLIES]
        more = "…" if len(info["pv"]) > MAX_PLIES else ""
        try:
            sans = self.converter.convert(self.start_fen, self.moves, pv, self._stopped)
        except Exception:
            sans = None
        if sans is None:
            return None if self._stopped() else " ".join(pv) + more  # fall back to engine notation
        return number_line(sans, self.stm, self.fullmove) + more

    def _run(self):
        while not self._stopped():
            if not self.wake.wait(0.25):
                continue
            self.wake.clear()
            if self._stopped():
                return
            with self.lock:
                snapshot = [self.latest[k] for k in sorted(self.latest)]
            results = []
            for info in snapshot:
                text = self._text(info) if self.need_text() else ""
                if text is None:
                    return
                results.append(dict(info, text=text))
            if results:
                self.publish(results)
            self.done.wait(self.interval)


class Analyzer:
    """Keeps one engine process analysing the position on the board the whole time ("go infinite"),
    whatever the mode and whatever is shown, so the evaluation is always the same and always live.

    * It only restarts when the POSITION changes, or the number of lines / threads is changed.
      Showing or hiding the eval, lines or suggestion, switching sides and so on never touch it.
    * It is a separate process from the one that plays the moves, so playing never interrupts it.
    * Results go to publish(generation, results); the window ignores results of an old generation."""

    def __init__(self, engine_path, converter, publish):
        self.engine = UCIEngine(engine_path)
        self.converter, self.publish = converter, publish
        self.key = None              # (start_fen, moves, lines, threads) being analysed now
        self.cancel = None
        self.pump = None
        self.gen = 0                 # grows with every restart / stop
        self.want_text = False       # True while the Lines box is visible (notation is only built then)
        self.frozen = False          # True while the search is frozen by Pause (the same search carries on after)

    def analyse(self, start_fen, moves, stm, fullmove, lines, threads, fresh=False):
        """Point the analysis at this position.  Returns True if a new search was started and False if
        the engine was already analysing exactly this (then nothing is touched).  fresh=True also
        clears the engine's memory first (a new game)."""
        key = (start_fen, tuple(moves), lines, threads)
        if key == self.key and self.cancel is not None and not fresh:
            return False
        self._stop_search()
        self.key = key
        self.gen += 1
        gen = self.gen
        cancel = threading.Event()
        self.cancel = cancel
        pump = InfoPump(self.converter, start_fen, list(moves), stm, fullmove, cancel,
                        lambda results: self.publish(gen, results), lines, need_text=lambda: self.want_text)
        self.pump = pump
        pump.start()
        moves = list(moves)

        def worker():
            try:
                if fresh and not cancel.is_set():
                    self.engine.new_game()
                self.engine.search(moves, None, pump.feed, cancel=cancel, multipv=lines, start_fen=start_fen,
                                   options={"Threads": threads, "Hash": ANALYSIS_HASH_MB})
            except (OSError, ValueError):
                pass                      # the engine process is gone (the window is closing)
            finally:
                pump.close()

        threading.Thread(target=worker, daemon=True).start()
        return True

    def nudge(self):
        """Publish the latest results again soon (used when the Lines box is switched on)."""
        if self.pump is not None:
            self.pump.wake.set()

    def freeze(self):
        """Pause: freeze the engine process, so the search keeps all it has found and resumes where it was.
        True if frozen, False if that did not work, None if there was no search to freeze."""
        if self.frozen:
            return True
        if self.cancel is None:
            return None
        self.frozen = self.engine.freeze()
        return self.frozen

    def thaw(self):
        """Resume a frozen search (and make sure the process is running, whatever happens next)."""
        if self.frozen or self.engine.frozen:
            self.engine.unfreeze()
        self.frozen = False

    def _stop_search(self):
        self.thaw()                  # a frozen engine cannot hear "stop"
        if self.cancel is not None:
            self.engine.request_stop(self.cancel)
            self.cancel = None

    def stop(self):
        """Stop analysing (game over)."""
        self._stop_search()
        self.key = None
        self.gen += 1

    def close(self):
        self.stop()
        self.engine.close()


# ---------------------------------------------------------------------------
# Window
# ---------------------------------------------------------------------------
class DragonangaWindow(Gtk.Window):
    def __init__(self, engine_path):
        super().__init__(title="Dragonanga Engine Tester (Fairy-Stockfish)")
        self.prefs_path = settings_path()
        self.prefs = load_settings(self.prefs_path)
        self.loading_prefs = True              # nothing is saved while the saved values are applied
        self.theme_name = self.prefs["theme"]
        self.theme = apply_gtk_theme(self.theme_name)     # before any widget exists, so nothing flashes
        self.board_scheme = self.prefs["board_scheme"]
        self.custom_light = self.prefs["custom_light"]    # '#RRGGBB' or None (not chosen yet)
        self.custom_dark = self.prefs["custom_dark"]
        self.custom_highlight = self.prefs["custom_highlight"]   # '#RRGGBB' or None (the default look)
        self.custom_marker = self.prefs["custom_marker"]
        self.lines_position = self.prefs["lines_position"]
        self.high_contrast = self.prefs["high_contrast_coords"]
        self.board_colours = self.make_board_colours()
        self.align_x = self.prefs["board_align_x"]        # where the board sits in the blank space beside it
        self.align_y = self.prefs["board_align_y"]        # ... and below it
        self.confirm_new_game = self.prefs["confirm_new_game"]   # New Game asks first (until "Do not ask again")
        self.restore_problem = None            # why the saved game could not be opened (told to the user once)
        self.move_menu = None                  # the right-click menu of the move list while it is open
        self.grip_hover = None                 # 'x' / 'y' while the pointer is over a grip
        self.grip_drag = None                  # (which, pointer start, alignment at the start) while dragging
        self.piece_drag = None                 # a piece being moved with the mouse (see begin_piece_drag)
        self.eval_layout_pending = False
        self.paused = False                    # Pause button: never saved, every start is un-paused
        self.pause_note = ""                   # extra words for the status line while paused
        self.paused_pos = None                 # the position the numbers on screen belong to while paused
        self.resuming = False                  # True during the sync_board() that follows a resume
        self.depth_floor = None                # after a resume: results below this depth are not shown
        self.visual_win = None                 # the Visual Settings window while it is open
        watch_titlebar(self)
        width, height = WINDOW_SIZE
        if self.prefs["show_lines"]:
            height += LINES_BOX_HEIGHT + 8     # room for the Lines box, so the board keeps its size
        self.set_default_size(width, height)
        self.connect("destroy", self.on_destroy)

        self.engine = UCIEngine(engine_path)   # plays the engine's moves
        self.oracle = UCIEngine(engine_path)   # rules questions for the notation converter
        self.converter = NotationConverter(self.oracle)
        # always-on analysis (evaluation, suggestion, lines) on a third engine process
        self.analyzer = Analyzer(engine_path, self.converter,
                                 lambda gen, results: GLib.idle_add(self.on_analysis_lines, gen, results))

        self.start_fen = None                  # None = normal start position, else an imported engine FEN
        self.start_stm = "w"
        self.tree = GameTree(None)             # every move played, with its variations
        self.current = self.tree.root          # the position on the board
        self.move_spans = []                   # (start offset, end offset, node id) in the move list text
        self.tag_styles = set()                # names of the move list text styles made for tag colours
        self.side_delta = 0                    # how much the window grew when the move list was shown
        self.fen = ""
        self.legal_moves = []
        self.in_check = False
        self.selected_sq = None
        self.mode = None
        self.human_sides = {"w"}
        self.thinking = False
        self.engine_gen = 0
        self.engine_cancel = None
        self.last_move = None
        self.flipped = False
        self.notes = Annotations()
        self.best_move = None                  # the engine's best move here (the Suggestion arrow)
        self.analysis_lines = []               # latest results of the always-on analysis
        self.analysis_fresh = True             # the next analysis starts with a cleared engine memory
        self.final_outcome = None              # set while the game on the board is over
        self.eval_info = None
        self.bar_pos = self.bar_target = 0.5   # eval bar: where it is drawn / where it is heading
        self.bar_timer = None
        self.lines_shown = False
        self.line_cache = None                 # what the Lines box shows now: (number of lines, texts)
        self.lines_delta = 0                   # window height added when the Lines box was shown
        self.side_shown = False
        self.piece_sets = find_piece_sets()    # {name: {(color, word): file}}
        self.piece_set_names = [TOKENS] + list(self.piece_sets)
        self.piece_images = None               # None = built-in tokens
        self.piece_set_name = TOKENS

        vbox = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=6)
        vbox.set_margin_top(8)
        vbox.set_margin_bottom(8)
        vbox.set_margin_start(8)
        vbox.set_margin_end(8)
        self.add(vbox)
        self.main_box = vbox

        # Row 1: game and mode
        row1 = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=8)
        vbox.pack_start(row1, False, False, 0)
        for label, handler in (
            ("New Game", lambda _: self.on_new_game()),
            ("Play as White", lambda _: self.set_mode("white")),
            ("Play as Black", lambda _: self.set_mode("black")),
            ("Analysis Mode", lambda _: self.set_mode("analysis")),
        ):
            btn = Gtk.Button(label=label)
            btn.connect("clicked", handler)
            row1.pack_start(btn, False, False, 0)

        # Strength sits at the right edge of row 1, exactly above Think Time on row 2.
        self.strength_spin = Gtk.SpinButton.new_with_range(1, 8, 1)
        self.strength_spin.set_value(DEFAULT_STRENGTH)
        self.strength_spin.set_tooltip_text(
            "How strong the engine is when it plays a move: 1 = weakest, 8 = full strength.\n"
            "The analysis (Eval, Lines, Suggestion) always uses full strength.")
        self.pack_spin_right(row1, "Strength (1-8):", self.strength_spin)

        # Row 2: position and view
        row2 = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=8)
        vbox.pack_start(row2, False, False, 0)

        btn_import = Gtk.Button(label="Import Position")
        btn_import.connect("clicked", self.on_import)
        row2.pack_start(btn_import, False, False, 0)

        btn_flip = Gtk.Button(label="Flip Board")
        btn_flip.connect("clicked", self.on_flip)
        row2.pack_start(btn_flip, False, False, 0)

        # The three view toggles.  They only show or hide things: the engine analyses all the time.
        self.eval_chk = self.add_toggle(row2, "Eval", "Show the evaluation bar (White's point of view)")
        self.lines_chk = self.add_toggle(row2, "Lines", "Show the engine's best lines")
        self.best_chk = self.add_toggle(row2, "Suggestion", "Draw the engine's best move on the board")

        # Pause / Resume: a small button with a drawn icon (two bars while running, a triangle while paused)
        self.btn_pause = Gtk.Button()
        self.pause_icon = Gtk.DrawingArea()
        self.pause_icon.set_size_request(12, 14)
        self.pause_icon.connect("draw", self.on_draw_pause)
        self.btn_pause.add(self.pause_icon)
        self.btn_pause.get_style_context().add_class("pausebtn")
        self.btn_pause.set_valign(Gtk.Align.CENTER)
        self.btn_pause.set_focus_on_click(False)
        self.btn_pause.connect("clicked", lambda _b: self.set_paused(not self.paused))
        self.pause_icon.show()
        row2.pack_start(self.btn_pause, False, False, 0)
        self.update_pause_button()

        self.time_spin = Gtk.SpinButton.new_with_range(0.5, 30.0, 0.5)
        self.time_spin.set_value(2.0)
        self.time_spin.set_tooltip_text("Thinking time per engine move at Strength 8 (levels 1-7 use short fixed times).")
        self.pack_spin_right(row2, "Think Time (sec):", self.time_spin)

        # Status & Eval labels
        # One status line: "Mode: .. | Move: .. | Legal moves: .. | FEN: ..".  It is clipped with "..." instead of
        # making the window wider; the whole text is its tooltip.
        self.status_label = Gtk.Label(label="Ready")
        self.status_label.set_xalign(0)
        self.status_label.set_ellipsize(Pango.EllipsizeMode.END)
        vbox.pack_start(self.status_label, False, False, 2)

        eval_row = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=8)
        vbox.pack_start(eval_row, False, False, 2)
        self.eval_row = eval_row

        # "+0.3 [=====bar=====] Depth: 18" -- shown while the Eval toggle is ticked
        self.eval_box = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=8)
        self.eval_score = Gtk.Label(label="--")
        self.eval_score.set_width_chars(5)
        self.eval_score.set_xalign(1)
        self.eval_score.set_tooltip_text("From White's point of view: + = White ahead, - = Black ahead, # = mate")
        self.eval_box.pack_start(self.eval_score, False, False, 0)
        self.eval_bar = Gtk.DrawingArea()
        self.eval_bar.set_size_request(100, 14)
        self.eval_bar.set_valign(Gtk.Align.CENTER)
        self.eval_bar.connect("draw", self.on_draw_eval)
        self.eval_box.pack_start(self.eval_bar, True, True, 0)
        self.eval_depth = Gtk.Label(label="Depth: --")
        self.eval_depth.set_width_chars(10)
        self.eval_depth.set_xalign(0)
        self.eval_box.pack_start(self.eval_depth, False, False, 0)
        for widget in (self.eval_score, self.eval_bar, self.eval_depth):
            widget.show()                      # shown individually: show_all() skips the hidden box
        self.eval_box.set_no_show_all(True)
        eval_row.pack_start(self.eval_box, True, True, 0)

        # Right end of the line, right to left: Move List, Redo Move, Undo Move, then Visual Settings
        self.move_chk = Gtk.CheckButton(label="Move List")
        self.move_chk.set_tooltip_text("Show the moves next to the board")
        self.move_chk.connect("toggled", self.on_move_list_toggled)
        eval_row.pack_end(self.move_chk, False, False, 0)

        self.btn_redo = Gtk.Button(label="Redo Move")
        self.btn_redo.connect("clicked", self.on_redo)
        self.make_compact(self.btn_redo)
        eval_row.pack_end(self.btn_redo, False, False, 0)

        self.btn_undo = Gtk.Button(label="Undo Move")
        self.btn_undo.connect("clicked", self.on_undo)
        self.make_compact(self.btn_undo)
        eval_row.pack_end(self.btn_undo, False, False, 0)

        # Visual Settings: pieces, board colours, where the engine lines go, Light / Dark mode
        self.btn_visual = Gtk.Button(label="Visual Settings")
        self.btn_visual.set_tooltip_text("Pieces, board colors, engine lines position, Light / Dark mode")
        self.btn_visual.connect("clicked", self.on_visual_settings)
        self.make_compact(self.btn_visual)
        eval_row.pack_end(self.btn_visual, False, False, 0)
        wanted = self.prefs["piece_set"] or DEFAULT_PIECE_SET
        self.load_piece_set(wanted if wanted in self.piece_set_names else TOKENS)  # the board is not built yet

        # Engine lines: a box of fixed height (about three lines, more lines scroll) with the number of
        # lines and the number of threads beside it.  Visible while the Lines toggle is ticked.
        self.lines_row = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=8)
        scroll = Gtk.ScrolledWindow()
        scroll.set_policy(Gtk.PolicyType.AUTOMATIC, Gtk.PolicyType.AUTOMATIC)
        scroll.set_shadow_type(Gtk.ShadowType.IN)
        scroll.set_size_request(-1, LINES_BOX_HEIGHT)
        scroll.set_min_content_height(LINES_BOX_HEIGHT)
        # Same white as the move list.
        scroll.get_style_context().add_class("dragon-surface")
        inner = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=2)
        inner.set_margin_start(6)
        inner.set_margin_top(3)
        inner.set_margin_bottom(3)
        self.line_labels = []
        self.line_tips = [""] * MAX_LINES
        for _ in range(MAX_LINES):
            lbl = Gtk.Label(label="")
            lbl.set_xalign(0)
            lbl.set_ellipsize(Pango.EllipsizeMode.END)
            lbl.set_has_tooltip(True)             # the tooltip is made on demand: the whole line, wrapped
            lbl.connect("query-tooltip", self.on_line_tooltip)
            inner.pack_start(lbl, False, False, 0)
            self.line_labels.append(lbl)
        scroll.add(inner)
        self.lines_row.pack_start(scroll, True, True, 0)

        controls = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=4)
        controls.set_valign(Gtk.Align.CENTER)
        self.lines_spin = Gtk.SpinButton.new_with_range(1, MAX_LINES, 1)
        self.lines_spin.set_value(self.prefs["lines"])
        self.lines_spin.set_tooltip_text(
            f"How many lines the engine works out (1-{MAX_LINES}). The evaluation is the top line.\n"
            "More lines slow the search down a little.")
        self.pack_spin_row(controls, "Lines:", self.lines_spin)
        self.threads_spin = Gtk.SpinButton.new_with_range(1, max_threads(), 1)
        self.threads_spin.set_value(self.prefs["threads"])
        self.threads_spin.set_tooltip_text(
            f"CPU threads the analysis may use (1-{max_threads()}, the number of processors in this computer).\n"
            "More threads reach deeper in the same time.")
        self.pack_spin_row(controls, "Threads:", self.threads_spin)
        controls.show()
        self.lines_row.pack_start(controls, False, False, 0)
        for widget in (scroll, inner, *self.line_labels):
            widget.show()
        self.lines_row.set_no_show_all(True)
        vbox.pack_start(self.lines_row, False, False, 2)

        # Board drawing area
        self.area = Gtk.DrawingArea()
        self.area.set_size_request(240, 240)
        self.area.add_events(
            Gdk.EventMask.BUTTON_PRESS_MASK
            | Gdk.EventMask.BUTTON_RELEASE_MASK
            | Gdk.EventMask.POINTER_MOTION_MASK
            | Gdk.EventMask.LEAVE_NOTIFY_MASK
        )
        self.area.connect("draw", self.on_draw)
        self.area.connect("leave-notify-event", self.on_leave)
        self.area.connect("size-allocate", self.on_area_allocated)
        self.area.connect("button-press-event", self.on_press)
        self.area.connect("button-release-event", self.on_release)
        self.area.connect("motion-notify-event", self.on_motion)
        body = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=8)
        vbox.pack_start(body, True, True, 0)
        body.pack_start(self.area, True, True, 0)
        self.build_move_panel(body)
        self.place_lines_row()                   # Top or Bottom, as chosen in Visual Settings

        # connect the view toggles and the spin boxes, then apply the saved settings
        self.eval_chk.connect("toggled", self.on_eval_toggled)
        self.lines_chk.connect("toggled", self.on_lines_toggled)
        self.best_chk.connect("toggled", self.on_suggestion_toggled)
        self.lines_spin.connect("value-changed", self.on_analysis_setting_changed)
        self.threads_spin.connect("value-changed", self.on_analysis_setting_changed)
        self.eval_chk.set_active(self.prefs["show_eval"])
        self.lines_chk.set_active(self.prefs["show_lines"])
        self.best_chk.set_active(self.prefs["show_suggestion"])
        self.move_chk.set_active(self.prefs["show_move_list"])

        self.set_mode("white")
        if not self.restore_active_game():
            self.new_game()
        self.loading_prefs = False
        if self.restore_problem:               # said once the window is up
            GLib.idle_add(self.report_restore_problem)

    # ----- move list panel -------------------------------------------------------
    def build_move_panel(self, body):
        """The scrollable move list with Import / Export PGN below it (hidden until 'Move List' is ticked)."""
        self.side = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=6)
        self.side.set_size_request(SIDE_WIDTH, -1)

        scroll = Gtk.ScrolledWindow()
        scroll.set_policy(Gtk.PolicyType.AUTOMATIC, Gtk.PolicyType.AUTOMATIC)
        scroll.set_shadow_type(Gtk.ShadowType.IN)
        self.move_view = Gtk.TextView()
        self.move_view.set_editable(False)
        self.move_view.set_cursor_visible(False)
        self.move_view.set_monospace(True)
        self.move_view.set_wrap_mode(Gtk.WrapMode.WORD_CHAR)
        self.move_view.set_left_margin(6)
        self.move_view.set_right_margin(6)
        self.move_view.set_top_margin(4)
        self.move_view.set_bottom_margin(4)
        self.move_view.connect("button-release-event", self.on_move_list_click)
        self.move_view.connect("button-press-event", self.on_move_list_press)
        self.move_view.get_style_context().add_class("dragon-surface")
        scroll.add(self.move_view)
        self.side.pack_start(scroll, True, True, 0)

        buf = self.move_view.get_buffer()
        self.theme_tags = {                                # the colours of these follow Light / Dark mode
            "num": buf.create_tag("num"),                  # move numbers
            "paren": buf.create_tag("paren"),              # the brackets around variations
            "current": buf.create_tag("current"),          # the move on the board
        }
        self.colour_move_tags()
        for level in range(1, MAX_INDENT + 1):             # one indent per variation level
            buf.create_tag(f"indent{level}", left_margin=6 + 14 * level)
        buf.create_mark("curmove", buf.get_start_iter(), True)

        buttons = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=6)
        btn_in = Gtk.Button(label="Import PGN")
        btn_in.connect("clicked", self.on_import_pgn)
        buttons.pack_start(btn_in, True, True, 0)
        btn_out = Gtk.Button(label="Export PGN")
        btn_out.connect("clicked", self.on_export_pgn)
        buttons.pack_start(btn_out, True, True, 0)
        self.side.pack_start(buttons, False, False, 0)

        # show_all() skips a no-show-all widget, so its children are shown one by one
        for widget in (scroll, self.move_view, buttons, btn_in, btn_out):
            widget.show()
        self.side.set_no_show_all(True)
        body.pack_start(self.side, False, False, 0)

    def on_move_list_toggled(self, chk):
        show = chk.get_active()
        if show == self.side_shown:
            return
        self.side_shown = show
        if show:
            self.side.show()
            self.side_delta = 0
            if not self.loading_prefs:
                # grow the window by the panel width, minus the blank space beside the board
                alloc = self.area.get_allocation()
                gap = max(0, alloc.width - min(alloc.width, alloc.height))
                self.side_delta = max(0, SIDE_WIDTH + 8 - gap)
                self.grow_window(dw=self.side_delta)
            self.refresh_move_list()
        else:
            self.side.hide()
            self.grow_window(dw=-self.side_delta)
            self.side_delta = 0
        self.save_prefs()

    def refresh_move_list(self):
        """Rebuild the move list text from the game tree and highlight the current move."""
        if not self.move_chk.get_active():
            return
        buf = self.move_view.get_buffer()
        buf.set_text("")
        self.move_spans = []
        pos, current_span = 0, None
        for seg in layout_move_list(self.tree):
            names = [seg.style] if seg.style in ("num", "paren") else []
            if seg.node is not None and seg.node.tag is not None and seg.node is not self.current:
                names.append(self.tag_style(buf, seg.node.tag.colour))     # (the move on the board stays yellow)
            if seg.level:
                names.append(f"indent{min(seg.level, MAX_INDENT)}")
            buf.insert_with_tags_by_name(buf.get_end_iter(), seg.text, *names)
            end = pos + len(seg.text)
            if seg.node is not None:
                self.move_spans.append((pos, end, seg.node.id))
                if seg.node is self.current:
                    current_span = (pos, end)
            pos = end
        if current_span:
            start = buf.get_iter_at_offset(current_span[0])
            buf.apply_tag_by_name("current", start, buf.get_iter_at_offset(current_span[1]))
            buf.move_mark_by_name("curmove", start)
            self.move_view.scroll_to_mark(buf.get_mark("curmove"), 0.1, False, 0.0, 0.0)
        else:
            self.move_view.scroll_to_mark(buf.get_mark("curmove"), 0.0, True, 0.0, 0.0)

    def node_at_offset(self, offset):
        """The game tree node whose move is written at this character offset of the list, or None."""
        i = bisect.bisect_right([span[0] for span in self.move_spans], offset) - 1
        if i >= 0 and self.move_spans[i][0] <= offset < self.move_spans[i][1]:
            return self.tree.nodes.get(self.move_spans[i][2])
        return None

    def node_at_event(self, view, event):
        """The move written under the mouse pointer in the move list, or None."""
        x, y = view.window_to_buffer_coords(Gtk.TextWindowType.WIDGET, int(event.x), int(event.y))
        found = view.get_iter_at_location(x, y)     # newer GTK returns (over_text, iter)
        over_text, it = found if isinstance(found, tuple) else (True, found)
        return self.node_at_offset(it.get_offset()) if over_text else None

    def on_move_list_click(self, view, event):
        if event.button != 1 or view.get_buffer().get_has_selection():
            return False                        # not a plain left click (e.g. the end of a text selection)
        node = self.node_at_event(view, event)
        if node is not None:
            self.go_to(node)
        return False

    def on_move_list_press(self, view, event):
        """Right click on a move: a small menu with "Tag Move" and "Delete Moves".  Anywhere else the text
        box keeps its own menu (Copy / Select All)."""
        if event.button != 3:
            return False
        node = self.node_at_event(view, event)
        if node is None:
            return False
        menu = Gtk.Menu()
        tag_item = Gtk.MenuItem(label="Tag Move")
        tag_item.connect("activate", lambda _item: self.tag_move(node))
        menu.append(tag_item)
        item = Gtk.MenuItem(label="Delete Moves")
        item.connect("activate", lambda _item: self.delete_moves(node))
        menu.append(item)
        menu.attach_to_widget(view, None)
        menu.show_all()
        self.move_menu = menu                   # keep it alive while it is on screen
        try:
            menu.popup_at_pointer(event)
        except AttributeError:                  # GTK older than 3.22
            menu.popup(None, None, None, None, event.button, event.time)
        return True

    def tag_move(self, node):
        """"Tag Move": ask for a name and a colour (or to remove the tag) and put it on `node`.  Returns True
        if the move's tag changed.  The tag is saved with the game at once."""
        if node is None or node.parent is None or self.tree.nodes.get(node.id) is not node:
            return False
        dialog = MoveTagDialog(self, move_label(self.tree, node), node.tag, self.board_colours, self.piece_images)
        answer = dialog.ask()
        if answer is None or self.tree.nodes.get(node.id) is not node:
            return False
        kind, tag = answer
        new = None
        if kind == "save":
            rgb = parse_hex_colour(tag.colour)
            if rgb is None:
                return False
            new = MoveTag(clean_tag_name(tag.name), to_hex(rgb))     # whatever the dialog says, a tag is always tidy
        if new == node.tag:
            return False
        node.tag = new
        self.restyle_move(node)
        self.area.queue_draw()                  # the board shows the tag of the move that is on it
        self.autosave_game()
        return True

    def tag_style(self, buf, colour):
        """Name of the move list's text style for a tag colour (made the first time it is needed)."""
        name = "tag" + colour.lstrip("#").upper()
        if name not in self.tag_styles:
            fore = "#FFFFFF" if relative_luminance(hex_to_unit(colour)) < TAG_TEXT_FLIP else "#111111"
            buf.create_tag(name, background=colour, foreground=fore)
            self.tag_styles.add(name)
        return name

    def restyle_move(self, node):
        """Show the node's current tag colour in the move list (no rebuild: the list keeps its place).  The
        move on the board stays yellow, whatever its tag."""
        if not self.move_chk.get_active():
            return
        for start, end, node_id in self.move_spans:
            if node_id == node.id:
                break
        else:
            return
        buf = self.move_view.get_buffer()
        first, last = buf.get_iter_at_offset(start), buf.get_iter_at_offset(end)
        for name in self.tag_styles:
            buf.remove_tag_by_name(name, first, last)
        if node.tag is not None and node is not self.current:
            buf.apply_tag_by_name(self.tag_style(buf, node.tag.colour), first, last)

    def confirm_delete_moves(self, node, board_moves_back):
        """The warning before moves are deleted.  True = go ahead.  Cancel is the default button, so a
        stray Enter key never deletes anything."""
        heading, text = delete_moves_text(self.tree, node, board_moves_back)
        dialog = Gtk.MessageDialog(transient_for=self, flags=0, message_type=Gtk.MessageType.WARNING,
                                   buttons=Gtk.ButtonsType.NONE, text=heading)
        dialog.set_title("Delete Moves")
        dialog.set_property("secondary-text", text)
        watch_titlebar(dialog)
        dialog.add_button("Cancel", Gtk.ResponseType.CANCEL)
        delete = dialog.add_button("Delete Moves", Gtk.ResponseType.OK)
        try:
            delete.get_style_context().add_class("destructive-action")     # red button in themes that have one
        except Exception:
            pass
        dialog.set_default_response(Gtk.ResponseType.CANCEL)
        answer = dialog.run()
        dialog.destroy()
        return answer == Gtk.ResponseType.OK

    def delete_moves(self, node):
        """Delete `node` and everything after it from the game (after asking).  Returns True if it did.
        Variations: see GameTree.delete_from."""
        if node is None or node.parent is None or self.tree.nodes.get(node.id) is not node:
            return False
        if not self.confirm_delete_moves(node, self.tree.contains(node, self.current)):
            return False
        if self.tree.nodes.get(node.id) is not node:
            return False                        # the game changed while the question was open
        was_inside = self.tree.contains(node, self.current)
        parent, _removed = self.tree.delete_from(node)
        if was_inside:                          # the position on the board is gone: back to just before it
            self.cancel_engine_move()
            self.current = parent
            self.tree.visit(parent)
            self.selected_sq = None
            self.last_move = parent.move
            self.notes.clear()
            self.sync_board()                   # also redraws the list and saves the game
            if not parent.children:
                self.maybe_engine_move()
        else:                                   # the board is untouched: nothing is restarted
            self.update_history_buttons()
            self.refresh_move_list()
            self.autosave_game()
        return True

    def load_piece_set(self, name):
        """Select the named picture set (TOKENS = the built-in drawn pieces)."""
        files = self.piece_sets.get(name)
        self.piece_set_name = name
        self.piece_images = PieceImages(files) if files else None
        if files and len(files) < len(ALL_PIECE_KEYS):
            print(f"[PIECES] '{name}' is incomplete, missing pieces are drawn as tokens")

    def use_piece_set(self, name):
        self.load_piece_set(name)
        self.area.queue_draw()
        self.refresh_visual_window()
        self.save_prefs()

    # ----- visual settings: board colours, engine lines position, Light / Dark mode --------------
    def on_visual_settings(self, _btn):
        if self.visual_win is not None:
            self.visual_win.present()
            return
        self.visual_win = VisualSettingsWindow(self)
        self.visual_win.show_all()
        self.visual_win.after_show()

    def refresh_visual_window(self):
        if self.visual_win is not None:
            self.visual_win.refresh_previews()

    def current_scheme_hexes(self):
        return scheme_hexes(self.board_scheme, self.custom_light, self.custom_dark)

    def custom_colour_hex(self, which):
        """The colour of one part of the Custom board as '#RRGGBB' - for the highlight and the marker
        that is the default look's colour until another one is chosen."""
        light_hex, dark_hex = self.current_scheme_hexes()
        if which == "light":
            return light_hex
        if which == "dark":
            return dark_hex
        if which == "highlight":
            return self.custom_highlight or HIGHLIGHT_DEFAULT_HEX
        return self.custom_marker or default_marker_hex(dark_hex)

    def make_board_colours(self):
        return board_colours(self.board_scheme, self.custom_light, self.custom_dark, self.high_contrast,
                             self.custom_highlight, self.custom_marker)

    def update_board_colours(self):
        self.board_colours = self.make_board_colours()
        self.area.queue_draw()
        self.refresh_visual_window()

    def set_high_contrast(self, on):
        if bool(on) == self.high_contrast:
            return
        self.high_contrast = bool(on)
        self.update_board_colours()
        self.save_prefs()

    def set_board_scheme(self, scheme):
        if scheme == self.board_scheme or scheme not in dict(SCHEME_CHOICES):
            return
        if scheme == CUSTOM and not (self.custom_light and self.custom_dark):
            # the first time: Custom starts from the colours that are on the board now
            self.custom_light, self.custom_dark = self.current_scheme_hexes()
        self.board_scheme = scheme
        self.update_board_colours()
        self.save_prefs()

    def set_custom_colour(self, which, hex_colour, commit=True):
        """Set one colour of the Custom board: 'light' / 'dark' squares, the 'highlight' (last move and
        selected square) or the 'marker' (legal-move dots).  hex_colour None puts the highlight or the
        marker back to its default look.  commit=False only shows the colour (while the colour picker
        is still open); it is saved when it is set again with commit=True."""
        if which not in ("light", "dark", "highlight", "marker"):
            return
        if hex_colour is None:
            if which in ("light", "dark"):
                return                           # the squares always have a colour
            rgb = None
        else:
            rgb = parse_hex_colour(hex_colour)
            if rgb is None:
                return
        value = to_hex(rgb) if rgb else None
        setattr(self, "custom_" + which, value)
        self.update_board_colours()
        if commit:
            self.save_prefs()

    def place_lines_row(self):
        """Top: just above the Eval line (so below the status line).  Bottom: the last thing in the window."""
        box = self.main_box
        if self.lines_position == "top":
            children = box.get_children()
            target = children.index(self.eval_row)
            if children.index(self.lines_row) < target:
                target -= 1                      # it is leaving a place before the Eval line
            box.reorder_child(self.lines_row, target)
        else:
            box.reorder_child(self.lines_row, -1)

    def set_lines_position(self, position):
        if position not in LINES_POSITIONS or position == self.lines_position:
            return
        self.lines_position = position
        self.place_lines_row()
        self.refresh_visual_window()
        self.save_prefs()

    def colour_move_tags(self):
        """Colour the move list's tags for the current Light / Dark mode."""
        theme = self.theme
        self.theme_tags["num"].set_property("foreground", theme["muted"])
        self.theme_tags["paren"].set_property("foreground", theme["muted"])
        self.theme_tags["current"].set_property("background", theme["current_bg"])
        self.theme_tags["current"].set_property("foreground", theme["current_fg"])

    def set_theme(self, name):
        """Switch every window between Light and Dark mode."""
        if name not in THEMES or name == self.theme_name:
            return
        self.theme_name = name
        self.theme = apply_gtk_theme(name)
        self.colour_move_tags()
        self.eval_bar.queue_draw()
        self.pause_icon.queue_draw()
        self.area.queue_draw()
        for window in (self, self.visual_win):
            if window is not None and os.name == "nt":
                set_titlebar_dark(window)
        self.refresh_visual_window()
        self.save_prefs()

    # ----- evaluation bar -------------------------------------------------------------
    def show_eval(self, info):
        """Show the evaluation of a result (None = nothing known yet): score, bar and depth."""
        self.eval_info = info
        self.eval_score.set_text(format_eval_short(info))
        depth = info.get("depth") if info else None
        self.eval_depth.set_text(f"Depth: {depth}" if depth is not None else "Depth: --")
        self.set_bar_target(eval_fraction(info))

    def clear_eval(self):
        self.show_eval(None)

    def show_final_eval(self, winner):
        """The game on the board is over: show the result instead of an evaluation."""
        self.eval_info = None
        self.eval_score.set_text({"w": "1-0", "b": "0-1", None: "\u00bd-\u00bd"}[winner])
        self.eval_depth.set_text("Game over")
        self.set_bar_target({"w": 1.0, "b": 0.0, None: 0.5}[winner])

    def set_bar_target(self, share):
        """Slide the bar towards `share` (White's part, 0..1)."""
        self.bar_target = share
        if not self.eval_chk.get_active():
            self.bar_pos = share                 # hidden: nothing to animate
        elif self.bar_timer is None and abs(self.bar_pos - share) > 0.003:
            self.bar_timer = GLib.timeout_add(16, self.step_bar)
        self.eval_bar.queue_draw()

    def step_bar(self):
        """One animation frame (about 60 per second): the bar covers a fifth of the remaining way."""
        gap = self.bar_target - self.bar_pos
        if abs(gap) < 0.003:
            self.bar_pos = self.bar_target
            self.bar_timer = None
            self.eval_bar.queue_draw()
            return False
        self.bar_pos += gap * 0.2
        self.eval_bar.queue_draw()
        return True

    def on_draw_eval(self, widget, cr):
        alloc = widget.get_allocation()
        draw_eval_bar(cr, alloc.width, alloc.height, self.bar_pos, self.theme)
        return False

    # ----- view toggles, spin boxes and saved settings -----------------------------------
    @staticmethod
    def add_toggle(row, text, tooltip):
        """"Text [ ]" -- the label first, then its check box.  Returns the check box."""
        box = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=2)
        box.pack_start(Gtk.Label(label=text), False, False, 0)
        chk = Gtk.CheckButton()
        chk.set_tooltip_text(tooltip)
        box.pack_start(chk, False, False, 0)
        row.pack_start(box, False, False, 0)
        return chk

    @staticmethod
    def pack_spin_row(box, text, spin):
        """"Label [spin]" as one line of a vertical box; the spin boxes line up."""
        row = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=6)
        label = Gtk.Label(label=text)
        label.set_width_chars(8)
        label.set_xalign(1)
        spin.set_width_chars(3)
        row.pack_start(label, False, False, 0)
        row.pack_start(spin, False, False, 0)
        row.show_all()
        box.pack_start(row, False, False, 0)

    def grow_window(self, dw=0, dh=0):
        """Make the window dw / dh pixels bigger (smaller if negative); growing stops at the screen size."""
        width, height = self.get_size()
        new_w, new_h = width + dw, height + dh
        try:
            screen = Gdk.Screen.get_default()
            if screen is not None:
                if dw > 0:
                    new_w = max(width, min(new_w, screen.get_width() - 40))
                if dh > 0:
                    new_h = max(height, min(new_h, screen.get_height() - 80))
        except Exception:
            pass
        self.resize(max(1, new_w), max(1, new_h))

    def on_eval_toggled(self, chk):
        if chk.get_active():
            self.eval_box.show()
            self.bar_pos = self.bar_target       # no sliding from wherever it was while hidden
            self.eval_bar.queue_draw()
        else:
            self.eval_box.hide()
        self.save_prefs()

    def on_lines_toggled(self, chk):
        show = chk.get_active()
        if show == self.lines_shown:
            return
        self.lines_shown = show
        self.analyzer.want_text = show           # the notation is only worked out while it is visible
        if show:
            self.lines_row.show()
            self.lines_delta = LINES_BOX_HEIGHT + 8
            if not self.loading_prefs:           # keep the board the same size
                self.grow_window(dh=self.lines_delta)
            self.analyzer.nudge()
        else:
            self.lines_row.hide()
            self.grow_window(dh=-self.lines_delta)
            self.lines_delta = 0
        self.refresh_lines_panel()
        self.save_prefs()

    def on_suggestion_toggled(self, chk):
        self.area.queue_draw()
        self.save_prefs()

    def on_analysis_setting_changed(self, _spin):
        """Lines or Threads changed: the only settings that make the analysis start again."""
        self.save_prefs()
        if not self.loading_prefs:
            self.update_analysis()

    def active_game(self):
        """The game to remember between runs -> (PGN text, UCI moves to the position on the board).  A game
        without moves and without an imported position is nothing to remember: (None, None)."""
        if not self.has_game_data():
            return None, None
        return tree_to_pgn(self.tree), " ".join(self.tree.moves(self.current))

    def autosave_game(self):
        """Write the game into the settings file.  Called after every change of the game, so a power cut
        or a crash loses nothing."""
        self.save_prefs()

    def current_prefs(self):
        game, at = self.active_game()
        return {
            "piece_set": self.piece_set_name,
            "show_eval": self.eval_chk.get_active(),
            "show_lines": self.lines_chk.get_active(),
            "show_suggestion": self.best_chk.get_active(),
            "show_move_list": self.move_chk.get_active(),
            "lines": int(self.lines_spin.get_value()),
            "threads": int(self.threads_spin.get_value()),
            "board_scheme": self.board_scheme,
            "custom_light": self.custom_light,
            "custom_dark": self.custom_dark,
            "custom_highlight": self.custom_highlight,
            "custom_marker": self.custom_marker,
            "lines_position": self.lines_position,
            "theme": self.theme_name,
            "high_contrast_coords": self.high_contrast,
            "board_align_x": round(self.align_x, 4),
            "board_align_y": round(self.align_y, 4),
            "confirm_new_game": self.confirm_new_game,
            "active_pgn": game,
            "active_position": at,
            "active_mode": self.mode if game else None,       # who plays whom is part of the game: reopening it
            "active_flipped": self.flipped if game else None,  # on your own turn must not let the engine move for you
        }

    def save_prefs(self):
        if not self.loading_prefs:
            save_settings(self.current_prefs(), self.prefs_path)

    @staticmethod
    def pack_spin_right(row, text, spin):
        """Put "label [spin]" at the right edge of a row. Both rows use the same label and spin
        widths, so the two spin boxes line up exactly above each other."""
        spin.set_width_chars(5)
        row.pack_end(spin, False, False, 0)   # pack_end: the first widget packed is the right-most
        label = Gtk.Label(label=text)
        label.set_width_chars(17)
        label.set_xalign(1)
        row.pack_end(label, False, False, 4)

    @staticmethod
    def make_compact(button):
        """Shrink a button's padding so it fits on a line of text."""
        try:
            css = Gtk.CssProvider()
            css.load_from_data(b"button.compact { padding: 0px 8px; min-height: 0px; min-width: 0px; }")
            Gtk.StyleContext.add_provider_for_screen(
                Gdk.Screen.get_default(), css, Gtk.STYLE_PROVIDER_PRIORITY_APPLICATION)
            button.get_style_context().add_class("compact")
        except Exception:
            pass  # purely cosmetic: keep the normal button if styling is unavailable

    def on_destroy(self, *_):
        try:
            self.cancel_engine_move()
            self.save_prefs()
            self.analyzer.close()
            self.engine.close()
            self.oracle.close()
        finally:
            Gtk.main_quit()

    # ----- modes and game flow ---------------------------------------------
    def is_human_turn(self):
        return self.turn_color() in self.human_sides

    def set_mode(self, mode):
        """Play as White / Play as Black / Analysis.  Never touches the moves played."""
        if mode == self.mode:
            # Same mode again: just put the board the right way round.
            if mode in ("white", "black"):
                self.flipped = mode == "black"
                self.area.queue_draw()
                self.save_prefs()
            return
        self.cancel_engine_move()
        self.mode = mode
        self.human_sides = set(MODES[mode][0])
        if mode == "white":
            self.flipped = False
        elif mode == "black":
            self.flipped = True
        self.selected_sq = None
        self.sync_board()
        self.maybe_engine_move()

    def new_game(self):
        """Back to the starting position; the mode and board orientation stay as they are."""
        self.cancel_engine_move()
        self.start_fen, self.start_stm = None, "w"
        self.tree = GameTree(None)
        self.current = self.tree.root
        self.selected_sq = None
        self.last_move = None
        self.notes.clear()
        self.engine.new_game()
        self.analysis_fresh = True
        self.clear_eval()
        self.sync_board()
        self.maybe_engine_move()

    def has_game_data(self):
        """True if there is anything a New Game would throw away: moves, or an imported position."""
        return bool(self.tree.root.children) or self.tree.start_fen is not None

    def on_new_game(self):
        """The New Game button.  It asks first when there is a game to lose (and the question has not
        been switched off with "Do not ask again")."""
        if self.confirm_new_game and self.has_game_data() and not self.ask_new_game():
            return
        self.new_game()

    def ask_new_game(self):
        """"Are you sure?" with a "Do not ask again" box.  True = start the new game.  The box only counts
        when the answer is yes: Cancel changes nothing."""
        dialog = Gtk.MessageDialog(transient_for=self, flags=0, message_type=Gtk.MessageType.QUESTION,
                                   buttons=Gtk.ButtonsType.NONE, text="Start a new game?")
        dialog.set_title("New Game")
        dialog.set_property("secondary-text",
                            "Any moves you have not saved (Export PGN) will be lost.\n"
                            "Are you sure you want to continue?")
        watch_titlebar(dialog)
        dialog.add_button("Cancel", Gtk.ResponseType.CANCEL)
        dialog.add_button("New Game", Gtk.ResponseType.OK)
        dialog.set_default_response(Gtk.ResponseType.CANCEL)
        again = Gtk.CheckButton(label="Do not ask again")
        dialog.get_message_area().pack_start(again, False, False, 6)
        again.show()
        answer = dialog.run()
        dont_ask = again.get_active()
        dialog.destroy()
        if answer != Gtk.ResponseType.OK:
            return False
        if dont_ask:
            self.confirm_new_game = False
            self.save_prefs()
        return True

    def on_undo(self, _):
        was_thinking = self.thinking
        self.cancel_engine_move()
        keep = undo_length(self.start_stm, self.current.ply, self.human_sides)
        if keep is None and not was_thinking:
            return
        if keep is not None:
            self.current = self.tree.ancestor(self.current, keep)   # the moves stay in the tree
            self.selected_sq = None
            self.last_move = self.current.move
            self.notes.clear()
        self.sync_board()
        self.maybe_engine_move()

    def on_redo(self, _):
        """Step forward along the line you came from; against the engine: your move and its reply."""
        was_thinking = self.thinking
        self.cancel_engine_move()
        node, steps = self.current, 0
        while True:
            nxt = self.tree.redo_child(node)
            if nxt is None:
                break
            node, steps = nxt, steps + 1
            if self.tree.stm_after(node) in self.human_sides:
                break
        if steps == 0 and not was_thinking:
            return
        if steps:
            self.current = node
            self.tree.visit(node)
            self.selected_sq = None
            self.last_move = node.move
            self.notes.clear()
        self.sync_board()
        self.maybe_engine_move()

    def go_to(self, node):
        """Jump to any move of the game (move list click). The engine only carries on by itself when
        this is the end of a line, so browsing an old game does not make it start thinking."""
        if node is self.current:
            return
        self.cancel_engine_move()
        self.current = node
        self.tree.visit(node)
        self.selected_sq = None
        self.last_move = node.move
        self.notes.clear()
        self.sync_board()
        if not node.children:
            self.maybe_engine_move()

    def push_move(self, uci):
        """Play `uci` from the current position: follow the existing branch or add a new one."""
        parent = self.current
        child = parent.child_for(uci)
        if child is None:
            try:
                san, fen = self.converter.san_move(self.start_fen, self.tree.moves(parent), uci)
            except Exception:
                san, fen = uci, None          # notation is cosmetic: never let it block a move
            child = self.tree.add(parent, uci, san, fen)
        self.current = child
        self.tree.visit(child)
        self.last_move = uci

    def on_flip(self, _):
        self.flipped = not self.flipped
        self.area.queue_draw()
        self.save_prefs()

    @property
    def moves(self):
        """UCI moves from the start position to the position on the board."""
        return self.tree.moves(self.current)

    def turn_color(self):
        parts = self.fen.split()
        return parts[1] if len(parts) > 1 else "w"

    def fullmove_number(self):
        parts = self.fen.split()
        try:
            return max(1, int(parts[5]))
        except (IndexError, ValueError):
            return 1

    def parse_fen_grid(self):
        grid = [[None for _ in range(8)] for _ in range(8)]
        if not self.fen:
            return grid
        rows = self.fen.split()[0].split("/")
        for r, row_str in enumerate(rows[:8]):
            c = 0
            for ch in row_str:
                if ch.isdigit():
                    c += int(ch)
                else:
                    if c < 8:
                        grid[r][c] = ch
                    c += 1
        return grid

    def set_status(self, text, markup=None):
        """The status line.  `markup` (Pango) is shown if given, else the plain text.  It is clipped to the
        window width, so the whole plain text is also its tooltip."""
        if markup is None:
            self.status_label.set_text(text)
        else:
            self.status_label.set_markup(markup)
        self.status_label.set_tooltip_text(text)

    def update_history_buttons(self):
        self.btn_undo.set_sensitive(undo_length(self.start_stm, self.current.ply, self.human_sides) is not None)
        self.btn_redo.set_sensitive(self.tree.redo_child(self.current) is not None)

    def sync_board(self):
        self.fen, self.legal_moves, self.in_check = self.engine.get_state(self.moves, self.start_fen)
        turn = "White" if self.turn_color() == "w" else "Black"
        mode = MODES[self.mode][1]
        self.update_history_buttons()
        self.final_outcome = None
        if not self.legal_moves:
            prev_fen = None
            if self.moves:  # position before the last move, to tell a baremate from a stalemate
                prev_fen = self.engine.get_state(self.moves[:-1], self.start_fen, quiet=True)[0]
            self.final_outcome = game_outcome(self.fen, self.in_check, prev_fen)
            self.set_status(game_over_text(self.fen, self.in_check, prev_fen))
        else:
            chk = " (IN CHECK!)" if self.in_check else ""
            paused = (" | PAUSED" + self.pause_note) if self.paused else ""
            fen = engine_fen_to_designer(self.fen)
            esc = html.escape
            self.set_status(                                    # the four labels are bold
                f"Mode: {mode}{paused} | Move: {turn}{chk} | Legal moves: {len(self.legal_moves)} | FEN: {fen}",
                f"<b>Mode:</b> {esc(mode)}{esc(paused)} | <b>Move:</b> {turn}{esc(chk)} | "
                f"<b>Legal moves:</b> {len(self.legal_moves)} | <b>FEN:</b> {esc(fen)}")
        self.update_analysis()
        self.area.queue_draw()
        self.refresh_move_list()
        self.autosave_game()

    # ----- importing a position ------------------------------------------------
    def check_start_position(self, engine_fen):
        """Raise ValueError unless the engine can load this position and the side NOT to move is not
        already in check (the engine happily loads illegal positions, so this has to be checked here)."""
        fen, _, _ = self.oracle.get_state([], engine_fen, quiet=True)
        if not fen:
            raise ValueError("The engine could not load that position.")
        parts = engine_fen.split()
        parts[1] = other_side(parts[1])
        _, _, opponent_in_check = self.oracle.get_state([], " ".join(parts), quiet=True)
        if opponent_in_check:
            mover = "White" if engine_fen.split()[1] == "w" else "Black"
            raise ValueError(
                f"Illegal position: the side that is not to move is in check ({mover} could capture its "
                "Queen Fairy). Fix the board or the side to move."
            )

    def load_position(self, text, notation=AUTO):
        """Set the board from pasted FEN text.  Returns the notation that was detected.
        Raises ValueError (with a readable message) and changes nothing if it is not usable."""
        engine_fen, used = parse_import_fen(text, notation)
        self.check_start_position(engine_fen)

        self.cancel_engine_move()
        self.start_fen, self.start_stm = engine_fen, engine_fen.split()[1]
        self.tree = GameTree(engine_fen)
        self.current = self.tree.root
        self.selected_sq = None
        self.last_move = None
        self.notes.clear()
        self.engine.new_game()
        self.analysis_fresh = True
        self.clear_eval()
        self.sync_board()
        self.maybe_engine_move()
        return used

    def on_import(self, _):
        dialog = Gtk.Dialog(title="Import Position", transient_for=self, flags=0)
        watch_titlebar(dialog)
        dialog.add_button("Cancel", Gtk.ResponseType.CANCEL)
        dialog.add_button("Import", Gtk.ResponseType.OK)
        dialog.set_default_response(Gtk.ResponseType.OK)
        box = dialog.get_content_area()
        box.set_spacing(6)

        intro = Gtk.Label(label="Paste a FEN. Designer letters (S G E H D Q K F M) are converted for the engine.")
        intro.set_xalign(0)
        box.pack_start(intro, False, False, 0)

        entry = Gtk.Entry()
        entry.set_width_chars(78)
        entry.set_text(engine_fen_to_designer(self.fen))  # current position, ready to edit
        entry.set_activates_default(True)
        box.pack_start(entry, False, False, 0)

        row = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=8)
        row.pack_start(Gtk.Label(label="Letters used:"), False, False, 0)
        combo = Gtk.ComboBoxText()
        for name, _value in NOTATION_CHOICES:
            combo.append_text(name)
        combo.set_active(0)
        row.pack_start(combo, False, False, 0)
        box.pack_start(row, False, False, 0)

        err = Gtk.Label(label="")
        err.set_xalign(0)
        err.set_line_wrap(True)
        err.set_max_width_chars(78)
        box.pack_start(err, False, False, 0)

        dialog.show_all()
        while dialog.run() == Gtk.ResponseType.OK:
            idx = combo.get_active()
            notation = NOTATION_CHOICES[idx][1] if 0 <= idx < len(NOTATION_CHOICES) else AUTO
            try:
                self.load_position(entry.get_text(), notation)
            except ValueError as e:
                err.set_text(str(e))
                continue
            except Exception as e:  # e.g. the engine process died
                err.set_text(f"Could not import: {e}")
                continue
            break
        dialog.destroy()

    # ----- PGN import / export ---------------------------------------------------------
    def pgn_text(self):
        """The whole game tree as PGN text.  The result is only filled in when the main line has
        ended the game (checkmate, stalemate, baremate or the lone-Queen draw)."""
        moves = self.tree.moves(self.tree.main_end())
        result = "*"
        fen, legal, in_check = self.oracle.get_state(moves, self.start_fen, quiet=True)
        if fen and not legal:
            prev_fen = self.oracle.get_state(moves[:-1], self.start_fen, quiet=True)[0] if moves else None
            result = pgn_result(fen, in_check, prev_fen)
        return tree_to_pgn(self.tree, result)

    def import_pgn_text(self, text):
        """Replace the game by the first game in this PGN text, variations included.  Raises
        ValueError (readable message) and changes nothing if the text cannot be used."""
        tree = pgn_to_tree(text, self.converter)
        if tree.start_fen:
            self.check_start_position(tree.start_fen)
        self.adopt_tree(tree)

    def adopt_tree(self, tree, current=None):
        """Put a game tree on the board, at `current` (default: the end of the main line)."""
        self.cancel_engine_move()
        self.start_fen, self.start_stm = tree.start_fen, tree.start_stm
        self.tree = tree
        self.current = current or tree.main_end()
        tree.visit(self.current)
        self.selected_sq = None
        self.last_move = self.current.move
        self.notes.clear()
        self.engine.new_game()
        self.analysis_fresh = True
        self.clear_eval()
        self.sync_board()
        if not self.current.children:                # the engine carries on only at the end of a line
            self.maybe_engine_move()

    @staticmethod
    def node_for_path(tree, path):
        """The position reached by the space-separated UCI moves `path` from the start (as far as they
        exist in the tree)."""
        node = tree.root
        for move in path.split():
            child = node.child_for(move)
            if child is None:
                break
            node = child
        return node

    def restore_active_game(self):
        """Open the game that was saved in the settings, on the position that was on the board.
        True if there was one.  If it cannot be read (a damaged file, moves the engine no longer accepts)
        this returns False and remembers why, so the app can say so and start a new game instead."""
        text = self.prefs.get("active_pgn")
        if not text:
            return False
        before = (self.mode, self.human_sides, self.flipped)
        try:
            tree = pgn_to_tree(text, self.converter, allow_empty=True)
            if tree.start_fen:
                self.check_start_position(tree.start_fen)
            mode, flipped = self.prefs.get("active_mode"), self.prefs.get("active_flipped")
            if mode in MODES:                     # who was playing whom, before the engine is asked to move
                self.mode, self.human_sides = mode, set(MODES[mode][0])
                self.flipped = flipped if flipped is not None else mode == "black"
            at = self.prefs.get("active_position")
            self.adopt_tree(tree, None if at is None else self.node_for_path(tree, at))
        except Exception as e:
            self.mode, self.human_sides, self.flipped = before
            self.restore_problem = str(e) or e.__class__.__name__
            return False
        return True

    def report_restore_problem(self):
        show_error("Your last game could not be opened, so a new game was started.\n\n"
                   f"{self.restore_problem}", self)
        self.restore_problem = None
        return False

    @staticmethod
    def pgn_file_dialog(parent, title, action):
        dialog = Gtk.FileChooserDialog(title=title, transient_for=parent, action=action)
        watch_titlebar(dialog)
        dialog.add_buttons("Cancel", Gtk.ResponseType.CANCEL,
                           "Save" if action == Gtk.FileChooserAction.SAVE else "Open", Gtk.ResponseType.OK)
        pgn = Gtk.FileFilter()
        pgn.set_name("PGN files (*.pgn)")
        pgn.add_pattern("*.pgn")
        pgn.add_pattern("*.PGN")
        dialog.add_filter(pgn)
        everything = Gtk.FileFilter()
        everything.set_name("All files")
        everything.add_pattern("*")
        dialog.add_filter(everything)
        return dialog

    def on_export_pgn(self, _):
        try:
            text = self.pgn_text()
        except Exception as e:
            show_error(f"Could not prepare the PGN:\n{e}", self)
            return
        dialog = self.pgn_file_dialog(self, "Export PGN", Gtk.FileChooserAction.SAVE)
        dialog.set_do_overwrite_confirmation(True)
        dialog.set_current_name("dragonanga.pgn")
        path = dialog.get_filename() if dialog.run() == Gtk.ResponseType.OK else None
        dialog.destroy()
        if not path:
            return
        if not os.path.splitext(path)[1]:
            path += ".pgn"
        try:
            with open(path, "w", encoding="utf-8", newline="\n") as f:
                f.write(text)
        except OSError as e:
            show_error(f"Could not save the file:\n{path}\n\n{e}", self)

    def on_import_pgn(self, _):
        dialog = Gtk.Dialog(title="Import PGN", transient_for=self, flags=0)
        watch_titlebar(dialog)
        dialog.add_button("Cancel", Gtk.ResponseType.CANCEL)
        dialog.add_button("Import", Gtk.ResponseType.OK)
        dialog.set_default_size(560, 400)
        box = dialog.get_content_area()
        box.set_spacing(6)

        intro = Gtk.Label(label="Paste a PGN below, or open a .pgn file. Moves use the designer letters "
                                "(Sc3, Gb4, Qxe7+ ...); variations in brackets are kept.")
        intro.set_xalign(0)
        intro.set_line_wrap(True)
        intro.set_max_width_chars(70)
        box.pack_start(intro, False, False, 0)

        scroll = Gtk.ScrolledWindow()
        scroll.set_policy(Gtk.PolicyType.AUTOMATIC, Gtk.PolicyType.AUTOMATIC)
        scroll.set_shadow_type(Gtk.ShadowType.IN)
        view = Gtk.TextView()
        view.set_monospace(True)
        view.set_wrap_mode(Gtk.WrapMode.WORD_CHAR)
        view.get_style_context().add_class("dragon-surface")
        scroll.add(view)
        box.pack_start(scroll, True, True, 0)
        buf = view.get_buffer()

        err = Gtk.Label(label="")
        err.set_xalign(0)
        err.set_line_wrap(True)
        err.set_max_width_chars(70)

        def open_file(_btn):
            chooser = self.pgn_file_dialog(dialog, "Open PGN file", Gtk.FileChooserAction.OPEN)
            path = chooser.get_filename() if chooser.run() == Gtk.ResponseType.OK else None
            chooser.destroy()
            if not path:
                return
            try:
                with open(path, encoding="utf-8-sig", errors="replace") as f:
                    buf.set_text(f.read())
                err.set_text("")
            except OSError as e:
                err.set_text(f"Could not read the file: {e}")

        btn_open = Gtk.Button(label="Open file...")
        btn_open.connect("clicked", open_file)
        row = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=8)
        row.pack_start(btn_open, False, False, 0)
        box.pack_start(row, False, False, 0)
        box.pack_start(err, False, False, 0)

        dialog.show_all()
        while dialog.run() == Gtk.ResponseType.OK:
            text = buf.get_text(buf.get_start_iter(), buf.get_end_iter(), True)
            try:
                self.import_pgn_text(text)
            except ValueError as e:
                err.set_text(str(e))
                continue
            except Exception as e:  # e.g. the engine process died
                err.set_text(f"Could not import: {e}")
                continue
            break
        dialog.destroy()

    # ----- Pause -----------------------------------------------------------------------------------
    PAUSE_TIP = ("Pause: freeze the analysis (the computer rests, nothing is lost) and stop the computer's moves.\n"
                 "What is on screen stays.")
    RESUME_TIP = "Resume: the analysis carries on exactly where it was, and the computer can move again"

    def position_key(self):
        return (self.start_fen, tuple(self.moves))

    def update_pause_button(self):
        self.btn_pause.set_tooltip_text(self.RESUME_TIP if self.paused else self.PAUSE_TIP)
        self.pause_icon.queue_draw()

    def on_draw_pause(self, widget, cr):
        """Two bars while running (click to pause), a triangle while paused (click to resume)."""
        alloc = widget.get_allocation()
        w, h = alloc.width, alloc.height
        r, g, b = hex_to_unit(self.theme["text"])
        cr.set_source_rgb(r, g, b)
        if self.paused:
            x0, y0, x1, y1 = (w - 10) / 2.0, (h - 12) / 2.0, (w + 10) / 2.0, (h + 12) / 2.0
            cr.move_to(x0, y0)
            cr.line_to(x1, (y0 + y1) / 2.0)
            cr.line_to(x0, y1)
            cr.close_path()
            cr.fill()
        else:
            top, bar_h = (h - 12) / 2.0, 12
            cr.rectangle((w - 10) / 2.0, top, 4, bar_h)
            cr.rectangle((w + 10) / 2.0 - 4, top, 4, bar_h)
            cr.fill()
        return False

    def set_paused(self, on):
        """Pause: the analysis stops and the computer does not move; the evaluation, lines and arrow stay
        as they are.  Resume: the analysis carries on and the computer moves if it is its turn."""
        on = bool(on)
        if on == self.paused:
            return
        self.paused = on
        self.update_pause_button()
        if on:
            self.cancel_engine_move()                 # its answer is dropped; it moves again after a resume
            self.paused_pos = self.position_key()
            self.depth_floor = None
            frozen = self.analyzer.freeze()           # the search stays exactly where it is, using no CPU
            self.pause_note = ""
            if frozen is False:                       # freezing did not work here: stop it (it restarts on resume)
                self.analyzer.stop()
                self.pause_note = " (analysis stopped, not frozen: it restarts on resume)"
            elif frozen is None:
                self.analyzer.stop()                  # nothing was searching (game over)
            self.sync_board()                         # the status line says "PAUSED"
        else:
            self.pause_note = ""
            self.analyzer.thaw()                      # a frozen search just carries on
            self.resuming = True
            try:
                self.sync_board()                     # starts analysing the position again
            finally:
                self.resuming = False
            self.maybe_engine_move()

    # ----- engine's own moves ------------------------------------------------------
    def maybe_engine_move(self):
        if self.paused or self.thinking or not self.legal_moves or self.is_human_turn():
            return
        self.trigger_engine_move()

    def trigger_engine_move(self):
        self.thinking = True
        self.engine_gen += 1
        gen = self.engine_gen
        cancel = threading.Event()
        self.engine_cancel = cancel
        self.set_status("Fairy-Stockfish is thinking...")
        skill, depth, movetime_ms = strength_settings(
            self.strength_spin.get_value(), int(self.time_spin.get_value() * 1000))
        moves, start_fen = list(self.moves), self.start_fen

        def worker():
            try:
                best = self.engine.search(moves, movetime_ms, lambda line: None, cancel=cancel,
                                          start_fen=start_fen, skill=skill, depth=depth)
            except (OSError, ValueError):
                return                    # the engine process is gone (the window is closing)
            GLib.idle_add(self.finish_engine_move, gen, best)

        threading.Thread(target=worker, daemon=True).start()

    def cancel_engine_move(self):
        """Abandon the engine's search; its answer is discarded."""
        if self.thinking:
            self.engine_gen += 1  # late result from the old search is ignored
            if self.engine_cancel is not None:
                self.engine.request_stop(self.engine_cancel)
            self.engine_cancel = None
            self.thinking = False

    def finish_engine_move(self, gen, bestmove):
        if gen != self.engine_gen:
            return False
        self.thinking = False
        self.engine_cancel = None
        if bestmove and bestmove != "(none)":
            self.push_move(bestmove)
        self.sync_board()
        self.maybe_engine_move()
        return False

    # ----- always-on analysis (evaluation, Suggestion arrow, Lines) --------------------------
    def update_analysis(self):
        """Aim the analysis at the position on the board.  If it is already analysing exactly this
        position (a view toggle, a change of side or mode...), nothing is restarted."""
        if not self.legal_moves:                      # game over
            self.analyzer.stop()
            self.best_move, self.analysis_lines = None, []
            outcome = self.final_outcome
            self.show_final_eval(outcome[1] if outcome else None)
        elif self.paused:                             # nothing is searched, and nothing on screen is erased...
            here = self.position_key()
            wanted = here + (int(self.lines_spin.get_value()), int(self.threads_spin.get_value()))
            if self.analyzer.frozen and self.analyzer.key != wanted:
                self.analyzer.stop()                  # the frozen search is of something else now: end it
            if here != self.paused_pos:               # ...unless the board moved on: those numbers are now wrong
                self.paused_pos = here
                self.best_move, self.analysis_lines = None, []
                self.clear_eval()
        else:
            restarted = self.analyzer.analyse(
                self.start_fen, list(self.moves), self.turn_color(), self.fullmove_number(),
                int(self.lines_spin.get_value()), int(self.threads_spin.get_value()), fresh=self.analysis_fresh)
            self.analysis_fresh = False
            if restarted:
                if self.resuming and self.eval_info:  # the same position as before the pause: keep showing the
                    self.depth_floor = self.eval_info.get("depth")   # old numbers until the new search is as deep
                else:                                 # the old arrow and lines belong to the old position
                    self.best_move, self.analysis_lines = None, []
                    self.depth_floor = None
        self.refresh_lines_panel()

    def on_analysis_lines(self, gen, results):
        if gen != self.analyzer.gen or not results:
            return False                              # a result of a position we have left
        if self.depth_floor is not None:              # just resumed: a shallower result would replace deeper numbers
            reached = results[0].get("depth")
            if reached is None or reached < self.depth_floor:
                return False
            self.depth_floor = None
        self.analysis_lines = results
        top = results[0]
        previous = self.best_move
        self.best_move = top["pv"][0] if top["pv"] else None
        self.show_eval(top)
        self.refresh_lines_panel()
        if self.best_chk.get_active() and self.best_move != previous:
            self.area.queue_draw()
        return False

    def refresh_lines_panel(self):
        """Fill the Lines box (the labels are only rewritten, the box never changes size)."""
        shown = int(self.lines_spin.get_value())
        rows = [""] * MAX_LINES
        tips = [""] * MAX_LINES                           # the whole line, for the tooltip
        if self.lines_chk.get_active():
            if not self.legal_moves:
                pass
            elif not self.is_human_turn():
                rows[0] = "(lines are shown on your turn)"
            elif self.analysis_lines:
                for i, info in enumerate(self.analysis_lines[:shown]):
                    rows[i] = format_line_row(info)
                    tips[i] = format_line_tooltip(info)
            else:
                rows[0] = "Paused" if self.paused else "Analysing\u2026"
        if (shown, rows, tips) == self.line_cache:
            return                                    # nothing to change (this runs several times a second)
        self.line_cache = (shown, rows, tips)
        for i, lbl in enumerate(self.line_labels):
            if i < shown:
                lbl.show()
            else:
                lbl.hide()
            lbl.set_markup(f"<tt>{html.escape(rows[i])}</tt>")
            self.line_tips[i] = tips[i] or rows[i]

    def on_line_tooltip(self, label, x, y, keyboard_mode, tooltip):
        """Tooltip of an engine line: the whole line in a label that wraps at TOOLTIP_WIDTH characters, so
        every wrapped line is full (GTK's own tooltip wraps at its own width, which broke the lines twice)."""
        text = self.line_tips[self.line_labels.index(label)]
        if not text:
            return False
        tip = Gtk.Label(label=text)
        tip.set_xalign(0)
        tip.set_line_wrap(True)
        tip.set_max_width_chars(TOOLTIP_WIDTH)
        tip.show()
        tooltip.set_custom(tip)
        return True

    # ----- mouse -------------------------------------------------------------
    def board_box(self):
        """(size, left, top, free_x, free_y) of the board inside its drawing area, right now."""
        alloc = self.area.get_allocation()
        return board_layout(alloc.width, alloc.height, self.align_x, self.align_y)

    def grips(self):
        alloc = self.area.get_allocation()
        size, left, top, free_x, free_y = self.board_box()
        return grip_rects(alloc.width, alloc.height, left, top, size, free_x, free_y)

    def event_to_sq(self, x, y):
        size, left, top, _fx, _fy = self.board_box()
        return point_to_sq(x - left, y - top, size, self.flipped)

    # ----- the board's alignment grips ---------------------------------------------------------------
    def set_alignment(self, x=None, y=None, save=True):
        """Move the board in the blank space around it (fractions 0..1) and keep the Eval bar with it."""
        if x is not None:
            self.align_x = min(1.0, max(0.0, x))
        if y is not None:
            self.align_y = min(1.0, max(0.0, y))
        self.area.queue_draw()
        self.schedule_eval_layout()
        if save:
            self.save_prefs()

    def start_grip_drag(self, which, event):
        self.grip_drag = (which, event.x if which == "x" else event.y, self.align_x if which == "x" else self.align_y)

    def drag_grip(self, event):
        which, start, align0 = self.grip_drag
        _size, _left, _top, free_x, free_y = self.board_box()
        free = free_x if which == "x" else free_y
        if free <= 0:
            return
        here = event.x if which == "x" else event.y
        fraction = snap_align(align0 + (here - start) / float(free), free)
        if which == "x":
            self.set_alignment(x=fraction, save=False)
        else:
            self.set_alignment(y=fraction, save=False)

    def end_grip_drag(self):
        if self.grip_drag is not None:
            self.grip_drag = None
            self.save_prefs()

    def cycle_grip(self, which):
        """Double-click: left -> centre -> right (top -> centre -> bottom) and round again."""
        self.grip_drag = None
        if which == "x":
            self.set_alignment(x=next_align_stop(self.align_x))
        else:
            self.set_alignment(y=next_align_stop(self.align_y))

    def update_grip_hover(self, which):
        if which == self.grip_hover:
            return
        self.grip_hover = which
        tip = None
        if which:
            tip = ("Drag to move the board sideways. Double-click: left, centre, right."
                   if which == "x" else "Drag to move the board up or down. Double-click: top, centre, bottom.")
        self.area.set_tooltip_text(tip)
        try:
            win = self.area.get_window()
            if win is not None:
                name = {"x": "ew-resize", "y": "ns-resize"}.get(which)
                win.set_cursor(Gdk.Cursor.new_from_name(win.get_display(), name) if name else None)
        except Exception:
            pass                                          # a missing cursor is only cosmetic
        self.area.queue_draw()

    def on_leave(self, widget, event):
        if self.grip_drag is None:
            self.update_grip_hover(None)
        return False

    def on_area_allocated(self, widget, allocation):
        self.schedule_eval_layout()

    def schedule_eval_layout(self):
        """Fit the Eval line to the board.  Done from the main loop, never from inside a layout pass."""
        if not self.eval_layout_pending:
            self.eval_layout_pending = True
            GLib.idle_add(self.layout_eval_line)

    def layout_eval_line(self):
        """The Eval bar runs from the board's left edge to its right edge ("+0.1 [bar] Depth: 27").  When the
        board is pushed to the right, the Visual Settings button would cross the board's right edge, so the
        bar is shortened to end at the button, as it does in a narrow window."""
        self.eval_layout_pending = False
        try:
            size, left, _top, _fx, _fy = self.board_box()
            row, button = self.eval_row.get_allocation(), self.btn_visual.get_allocation()
            if size <= 0 or row.width <= 1 or button.width <= 1:
                return False                                  # not laid out yet
            avail = button.x - 8 - row.x                      # room to the left of the buttons
            start, end = eval_margins(left, size, avail, self.eval_min_width())
            if (start, end) != (self.eval_box.get_margin_start(), self.eval_box.get_margin_end()):
                self.eval_box.set_margin_start(start)
                self.eval_box.set_margin_end(end)
        except Exception:
            pass                                              # the Eval line is cosmetic: never break the app
        return False

    def eval_min_width(self):
        """The least width the Eval bar line needs (score + bar + depth), without the margins set on it."""
        try:
            width = self.eval_box.get_preferred_width()[0]
            return max(120, int(width) - self.eval_box.get_margin_start() - self.eval_box.get_margin_end())
        except Exception:
            return 300

    @staticmethod
    def brush_for(state):
        if state & Gdk.ModifierType.SHIFT_MASK:
            return "red"
        if state & Gdk.ModifierType.CONTROL_MASK:
            return "orange"
        if state & Gdk.ModifierType.MOD1_MASK:
            return "purple"
        return "green"

    def on_press(self, widget, event):
        if event.button == 1:
            grip = hit_grip(self.grips(), event.x, event.y)
            if grip:
                if event.type == Gdk.EventType._2BUTTON_PRESS:
                    self.cycle_grip(grip)
                else:
                    self.start_grip_drag(grip, event)
                return True
        sq = self.event_to_sq(event.x, event.y)
        if event.button == 3:
            if sq:
                self.notes.begin(sq, self.brush_for(event.state))
                self.area.queue_draw()
        elif event.button == 1:
            if self.notes.clear():
                self.area.queue_draw()
            self.handle_left_click(sq)
            if sq is not None and self.selected_sq == sq:        # a piece that can move is selected: it may be
                self.begin_piece_drag(sq, event)                  # picked up too (click, click still works)
        return True

    def on_motion(self, widget, event):
        if self.grip_drag is not None:
            self.drag_grip(event)
            return True
        if self.live_drag() is not None:
            if event.state & Gdk.ModifierType.BUTTON1_MASK:
                self.move_piece_drag(event)
            else:                                             # the button was let go somewhere we did not see
                self.end_piece_drag()
            return True
        self.update_grip_hover(hit_grip(self.grips(), event.x, event.y))
        if self.notes.drag_from is not None:
            sq = self.event_to_sq(event.x, event.y)
            if sq != self.notes.drag_to:
                self.notes.update(sq)
                self.area.queue_draw()
        return True

    def on_release(self, widget, event):
        if event.button == 1 and self.grip_drag is not None:
            self.end_grip_drag()
            return True
        if event.button == 1 and self.piece_drag is not None:
            self.drop_piece(event)
            return True
        if event.button == 3 and self.notes.drag_from is not None:
            self.notes.finish(self.event_to_sq(event.x, event.y))
            self.area.queue_draw()
        return True

    def move_to(self, start, target):
        """Play the move from square `start` to square `target` if it is legal (asking which piece when it
        is a promotion).  Returns "played", "cancelled" (the promotion window was closed: nothing is played
        and the piece stays selected) or "illegal" (no such move)."""
        matching = [m for m in self.legal_moves if m.startswith(start + target)]
        if not matching:
            return "illegal"
        chosen_move = matching[0]
        if len(matching) > 1:
            chosen_move = self.ask_promotion(matching)
            if chosen_move is None:
                self.area.queue_draw()
                return "cancelled"
        self.selected_sq = None
        self.make_move(chosen_move)
        return "played"

    def handle_left_click(self, clicked):
        if clicked is None or self.thinking or not self.is_human_turn() or not self.legal_moves:
            return

        if self.selected_sq:
            if self.move_to(self.selected_sq, clicked) != "illegal":
                return

        # Select piece if it has legal moves starting from this square
        if any(m.startswith(clicked) for m in self.legal_moves):
            self.selected_sq = clicked
        else:
            self.selected_sq = None
        self.area.queue_draw()

    # ----- moving a piece with the mouse (hold the button, move, let go) -----------------------------------------
    # Clicking a piece and then its target works as always.  A piece that is selected can also be taken with
    # the button held: it follows the pointer (its own square is empty meanwhile) and is played where it is
    # dropped if that is a legal move.  Dropped anywhere else - off the board, on its own square, on a square
    # it cannot go to - it goes back and stays selected.
    def begin_piece_drag(self, sq, event):
        """The button went down on the selected piece `sq`: it is picked up once the pointer has moved a little
        (a plain click only selects, as it always did)."""
        if self.thinking or not self.is_human_turn() or not self.legal_moves:
            return
        piece = grid_piece(self.parse_fen_grid(), sq)
        if not piece:
            return
        self.piece_drag = {"from": sq, "piece": piece, "node": self.current, "start": (event.x, event.y),
                           "x": event.x, "y": event.y, "active": False}

    def live_drag(self, clear=True):
        """The piece drag in progress, or None.  A drag does not outlive its position: if the game moved on
        (Undo, a click in the move list, the engine playing ...) it is dropped."""
        drag = self.piece_drag
        if drag is not None and (drag["node"] is not self.current or self.thinking or not self.legal_moves):
            if clear:
                self.end_piece_drag()
            return None
        return drag

    def piece_drag_box(self):
        """The rectangle (x, y, w, h) the lifted piece covers on the screen, with a little spare."""
        drag = self.piece_drag
        half = self.board_box()[0] / 16.0 + 3
        return (int(drag["x"] - half), int(drag["y"] - half), int(2 * half) + 2, int(2 * half) + 2)

    def set_grab_cursor(self, grabbing):
        try:
            win = self.area.get_window()
            if win is not None:
                win.set_cursor(Gdk.Cursor.new_from_name(win.get_display(), "grabbing") if grabbing else None)
        except Exception:
            pass                                          # a missing cursor is only cosmetic

    def move_piece_drag(self, event):
        drag = self.piece_drag
        if not drag["active"]:
            if math.hypot(event.x - drag["start"][0], event.y - drag["start"][1]) < DRAG_START_PIXELS:
                return
            drag["active"] = True                         # picked up: its square empties
            drag["x"], drag["y"] = event.x, event.y
            self.set_grab_cursor(True)
            self.area.queue_draw()
            return
        old = self.piece_drag_box()
        drag["x"], drag["y"] = event.x, event.y
        new = self.piece_drag_box()                       # only the old and the new place need drawing again
        left, top = min(old[0], new[0]), min(old[1], new[1])
        right, bottom = max(old[0] + old[2], new[0] + new[2]), max(old[1] + old[3], new[1] + new[3])
        self.area.queue_draw_area(left, top, right - left, bottom - top)

    def end_piece_drag(self):
        """Forget the drag: the piece is back on its square."""
        if self.piece_drag is not None:
            was_lifted = self.piece_drag["active"]
            self.piece_drag = None
            if was_lifted:
                self.set_grab_cursor(False)
                self.area.queue_draw()

    def drop_piece(self, event):
        """The button went up: play the move if the piece was let go on a square it can move to."""
        drag = self.live_drag()
        self.end_piece_drag()
        if drag is None or not drag["active"]:
            return                                        # a click without a move of the mouse: nothing to do
        target = self.event_to_sq(event.x, event.y)
        if target is None or target == drag["from"]:
            return
        self.move_to(drag["from"], target)                # illegal / cancelled: it stays where it was, selected

    def ask_promotion(self, matching_moves):
        dialog = Gtk.Dialog(title="Promote Piece", transient_for=self, flags=0)
        watch_titlebar(dialog)
        box = dialog.get_content_area()
        box.set_spacing(6)
        box.pack_start(Gtk.Label(label="Choose promotion piece:"), False, False, 4)
        for idx, m in enumerate(matching_moves):
            sym, pname = display_piece(m[4:])
            dialog.add_button(f"{sym} ({pname})", idx)
        dialog.show_all()
        resp = dialog.run()
        dialog.destroy()
        if 0 <= resp < len(matching_moves):
            return matching_moves[resp]
        return None                                  # window closed / Esc: the move is cancelled

    def make_move(self, uci_move):
        self.push_move(uci_move)
        self.notes.clear()
        self.sync_board()
        self.maybe_engine_move()

    # ----- drawing -----------------------------------------------------------
    def on_draw(self, widget, cr):
        size, left, top, _free_x, _free_y = self.board_box()

        targets = set()
        if self.selected_sq:
            for m in self.legal_moves:
                if m.startswith(self.selected_sq):
                    targets.add(m[2:4])

        grid = self.parse_fen_grid()
        drag = self.live_drag(clear=False)
        lifted = None
        if drag is not None and drag["active"]:               # the piece in the hand: its square is empty
            row, col = sq_to_screen(drag["from"], False)      # (the same numbers index the FEN grid)
            lifted, grid[row][col] = grid[row][col], None
        cr.save()
        cr.translate(left, top)
        draw_board(
            cr, size, grid, self.flipped, self.selected_sq, targets,
            self.last_move, self.notes,
            self.best_move if self.best_chk.get_active() and self.legal_moves and self.is_human_turn() else None,
            self.piece_images,
            self.board_colours,
            self.current.tag if self.last_move and self.current.move == self.last_move else None,
        )
        cr.restore()
        for which, rect in self.grips().items():              # the alignment grips, only when there is room
            if rect:
                active = self.grip_hover == which or (self.grip_drag is not None and self.grip_drag[0] == which)
                draw_grip(cr, rect, which == "x", GRIP_ACTIVE if active else GRIP_COLOUR)
        if lifted:                                            # above everything, under the pointer
            sq = size / 8.0
            draw_piece(cr, lifted, drag["x"] - sq / 2.0, drag["y"] - sq / 2.0, sq, self.piece_images)


# ---------------------------------------------------------------------------
# Visual Settings window, its colour picker and the Light / Dark switch
# ---------------------------------------------------------------------------
class ThemeSwitch:
    """The sliding Light / Dark switch: the moon (Dark Mode) on the left, the sun (Light Mode) on the
    right.  Click it, or use the space bar / arrow keys when it has the focus."""
    WIDTH, HEIGHT = 64, 30

    def __init__(self, light, on_toggle):
        self.light = light
        self.on_toggle = on_toggle               # called with True (Light) / False (Dark) after a click
        self.pos = self.target = 1.0 if light else 0.0
        self.timer = None
        self.gone = False
        self.widget = Gtk.DrawingArea()
        self.widget.set_size_request(self.WIDTH, self.HEIGHT)
        self.widget.set_can_focus(True)
        self.widget.add_events(Gdk.EventMask.BUTTON_PRESS_MASK | Gdk.EventMask.KEY_PRESS_MASK)
        self.widget.set_tooltip_text("Light Mode (sun) / Dark Mode (moon)")
        self.widget.connect("draw", self.on_draw)
        self.widget.connect("button-press-event", self.on_press)
        self.widget.connect("key-press-event", self.on_key)
        self.widget.connect("destroy", self.on_destroy)

    def on_destroy(self, *_):
        self.gone = True

    def on_draw(self, widget, cr):
        draw_theme_switch(cr, self.WIDTH, self.HEIGHT, self.pos)
        return False

    def set_light(self, light):
        """Slide the knob to Light or Dark without telling anyone."""
        self.light = light
        self.target = 1.0 if light else 0.0
        if self.timer is None and abs(self.pos - self.target) > 0.01:
            self.timer = GLib.timeout_add(16, self.step)
        self.widget.queue_draw()

    def step(self):
        gap = self.target - self.pos
        if self.gone or abs(gap) < 0.01:
            self.pos = self.target
            self.timer = None
            if not self.gone:
                self.widget.queue_draw()
            return False
        self.pos += gap * 0.25
        self.widget.queue_draw()
        return True

    def choose(self, light):
        if light != self.light:
            self.set_light(light)
            self.on_toggle(light)

    def on_press(self, widget, event):
        if event.button == 1:
            widget.grab_focus()
            self.choose(not self.light)
        return True

    def on_key(self, widget, event):
        key = event.keyval
        if key in (Gdk.KEY_space, Gdk.KEY_Return, Gdk.KEY_KP_Enter):
            self.choose(not self.light)
        elif key == Gdk.KEY_Left:
            self.choose(False)
        elif key == Gdk.KEY_Right:
            self.choose(True)
        else:
            return False
        return True


class ColourPickerDialog(Gtk.Dialog):
    """A colour picker that needs nothing but GTK (so it looks and works the same on Windows and Linux):
    click or drag in the square and on the rainbow bar, type the Red / Green / Blue numbers, or type
    a hex code.  `on_change(hex)` is called on every change, so the board can follow along."""
    SV_W, SV_H, HUE_H = 230, 170, 20

    def __init__(self, parent, title, start_hex, on_change=None):
        super().__init__(title=title, transient_for=parent, flags=0)
        watch_titlebar(self)
        self.on_change = on_change
        self.syncing = False                     # True while the boxes are being filled in by the program
        self.drag = None                         # "sv" or "hue" while the mouse button is down
        self.start_rgb = parse_hex_colour(start_hex) or (255, 255, 255)
        self.rgb = self.start_rgb
        self.h, self.s, self.v = rgb_to_hsv(self.rgb)

        self.add_button("Cancel", Gtk.ResponseType.CANCEL)
        self.add_button("OK", Gtk.ResponseType.OK)
        self.set_default_response(Gtk.ResponseType.OK)
        box = self.get_content_area()
        box.set_spacing(10)
        box.set_border_width(10)
        main = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=18)
        box.pack_start(main, True, True, 0)

        left = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=10)
        main.pack_start(left, False, False, 0)
        self.sv_area = self.make_area(self.SV_W, self.SV_H, self.on_draw_sv, "sv")
        self.hue_area = self.make_area(self.SV_W, self.HUE_H, self.on_draw_hue, "hue")
        left.pack_start(self.sv_area, False, False, 0)
        left.pack_start(self.hue_area, False, False, 0)

        right = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=12)
        main.pack_start(right, True, True, 0)

        compare = Gtk.Grid()
        compare.set_column_spacing(8)
        compare.set_row_spacing(4)
        self.new_area = Gtk.DrawingArea()
        self.new_area.set_size_request(96, 30)
        self.new_area.connect("draw", lambda w, cr: self.paint_swatch(w, cr, self.rgb))
        self.old_area = Gtk.DrawingArea()
        self.old_area.set_size_request(96, 30)
        self.old_area.connect("draw", lambda w, cr: self.paint_swatch(w, cr, self.start_rgb))
        for row, (text, area) in enumerate((("New", self.new_area), ("Current", self.old_area))):
            label = Gtk.Label(label=text)
            label.set_xalign(0)
            compare.attach(label, 0, row, 1, 1)
            compare.attach(area, 1, row, 1, 1)
        right.pack_start(compare, False, False, 0)

        fields = Gtk.Grid()
        fields.set_column_spacing(8)
        fields.set_row_spacing(6)
        self.spins = []
        for row, (letter, value) in enumerate(zip("RGB", self.rgb)):
            label = Gtk.Label(label=letter)
            label.set_xalign(1)
            spin = Gtk.SpinButton.new_with_range(0, 255, 1)
            spin.set_value(value)
            spin.set_width_chars(4)
            fields.attach(label, 0, row, 1, 1)
            fields.attach(spin, 1, row, 1, 1)
            self.spins.append(spin)
        hex_label = Gtk.Label(label="Hex")
        hex_label.set_xalign(1)
        self.hex_entry = Gtk.Entry()
        self.hex_entry.set_max_length(7)
        self.hex_entry.set_width_chars(9)
        self.hex_entry.set_text(to_hex(self.rgb))
        fields.attach(hex_label, 0, 3, 1, 1)
        fields.attach(self.hex_entry, 1, 3, 1, 1)
        right.pack_start(fields, False, False, 0)
        for spin in self.spins:                  # connected last, so filling in the start values says nothing
            spin.connect("value-changed", self.on_spin)
        self.hex_entry.connect("changed", self.on_hex_changed)
        self.hex_entry.connect("activate", lambda *_: self.normalise_hex())
        self.hex_entry.connect("focus-out-event", lambda *_: self.normalise_hex())

    def make_area(self, width, height, draw, kind):
        area = Gtk.DrawingArea()
        area.set_size_request(width, height)
        area.add_events(Gdk.EventMask.BUTTON_PRESS_MASK | Gdk.EventMask.BUTTON_RELEASE_MASK
                        | Gdk.EventMask.POINTER_MOTION_MASK)
        area.connect("draw", draw)
        area.connect("button-press-event", lambda w, e: self.on_press(w, e, kind))
        area.connect("motion-notify-event", lambda w, e: self.on_motion(w, e, kind))
        area.connect("button-release-event", self.on_release)
        return area

    @staticmethod
    def size_of(widget):
        alloc = widget.get_allocation()
        return max(1, alloc.width), max(1, alloc.height)

    def on_draw_sv(self, widget, cr):
        width, height = self.size_of(widget)
        draw_sv_square(cr, width, height, self.h, self.s, self.v)
        return False

    def on_draw_hue(self, widget, cr):
        width, height = self.size_of(widget)
        draw_hue_strip(cr, width, height, self.h)
        return False

    @staticmethod
    def paint_swatch(widget, cr, rgb):
        alloc = widget.get_allocation()
        draw_swatch(cr, alloc.width, alloc.height, tuple(c / 255.0 for c in rgb))
        return False

    # ----- mouse: dragging in the square / on the rainbow bar ---------------------------------------
    def on_press(self, widget, event, kind):
        if event.button != 1:
            return False
        self.drag = kind
        self.drag_to(widget, event)
        return True

    def on_motion(self, widget, event, kind):
        if self.drag != kind:
            return False
        self.drag_to(widget, event)
        return True

    def on_release(self, widget, event):
        self.drag = None
        return True

    def drag_to(self, widget, event):
        width, height = self.size_of(widget)
        x = max(0.0, min(1.0, event.x / width))
        if self.drag == "sv":
            self.s = x
            self.v = 1.0 - max(0.0, min(1.0, event.y / height))
        else:
            self.h = x
        self.rgb = hsv_to_rgb(self.h, self.s, self.v)
        self.push(skip=None)

    # ----- the number boxes and the hex code -------------------------------------------------------
    def on_spin(self, _spin):
        if not self.syncing:
            self.set_from_rgb(tuple(int(spin.get_value()) for spin in self.spins), skip="spin")

    def on_hex_changed(self, entry):
        if self.syncing:
            return
        rgb = parse_hex_colour(entry.get_text())
        if rgb is not None:                      # half-typed codes are simply ignored
            self.set_from_rgb(rgb, skip="hex")

    def normalise_hex(self):
        """Write the code as '#RRGGBB' again (after typing 'abc', or when the box is left)."""
        self.syncing = True
        self.hex_entry.set_text(to_hex(self.rgb))
        self.syncing = False
        return False

    def set_from_rgb(self, rgb, skip):
        self.rgb = tuple(rgb)
        h, s, v = rgb_to_hsv(self.rgb)
        if s > 0 and v > 0:                      # a grey has no hue of its own: keep the bar where it is
            self.h = h
        self.s, self.v = s, v
        self.push(skip)

    def push(self, skip):
        """Show self.rgb in every part of the picker except the box the person is typing in."""
        self.syncing = True
        if skip != "spin":
            for spin, value in zip(self.spins, self.rgb):
                spin.set_value(value)
        if skip != "hex":
            self.hex_entry.set_text(to_hex(self.rgb))
        self.syncing = False
        for area in (self.sv_area, self.hue_area, self.new_area):
            area.queue_draw()
        if self.on_change is not None:
            self.on_change(to_hex(self.rgb))

    def choose(self):
        """Show the picker and wait for it.  Returns the chosen '#RRGGBB', or None if it was cancelled."""
        self.show_all()
        response = self.run()
        result = to_hex(self.rgb) if response == Gtk.ResponseType.OK else None
        self.destroy()
        return result


class MoveTagDialog(Gtk.Dialog):
    """"Tag Move": a name and a colour for one move of the game, with a picture of how it will look on the
    board.  ask() returns ("save", MoveTag), ("remove", None) (only offered when the move already has a tag)
    or None when the window is cancelled."""
    REMOVE = 1000                                    # the response of the Remove Tag button
    PREVIEW = 120

    def __init__(self, parent, move_text, tag, colours, images):
        super().__init__(title="Tag Move", transient_for=parent, flags=0)
        watch_titlebar(self)
        self.colours, self.images = colours, images
        self.colour_hex = tag.colour if tag else DEFAULT_TAG_COLOUR
        self.add_button("Cancel", Gtk.ResponseType.CANCEL)
        if tag is not None:
            self.add_button("Remove Tag", self.REMOVE)
        self.add_button("Save", Gtk.ResponseType.OK)
        self.set_default_response(Gtk.ResponseType.OK)

        box = self.get_content_area()
        box.set_spacing(10)
        box.set_border_width(12)
        title_label = Gtk.Label(label=f"Tag for {move_text}")
        title_label.set_xalign(0)
        box.pack_start(title_label, False, False, 0)

        main = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=18)
        box.pack_start(main, True, True, 0)
        fields = Gtk.Grid()
        fields.set_column_spacing(10)
        fields.set_row_spacing(12)
        main.pack_start(fields, True, True, 0)

        name_label = Gtk.Label(label="Name:")
        name_label.set_xalign(0)
        self.name_entry = Gtk.Entry()
        self.name_entry.set_max_length(MAX_TAG_NAME)
        self.name_entry.set_width_chars(MAX_TAG_NAME)
        self.name_entry.set_placeholder_text("e.g. Brilliant!!")
        self.name_entry.set_activates_default(True)
        self.name_entry.set_text(tag.name if tag else "")
        self.name_entry.connect("changed", lambda _e: self.preview.queue_draw())
        fields.attach(name_label, 0, 0, 1, 1)
        fields.attach(self.name_entry, 1, 0, 1, 1)

        colour_label = Gtk.Label(label="Color:")
        colour_label.set_xalign(0)
        colour_label.set_valign(Gtk.Align.START)
        fields.attach(colour_label, 0, 1, 1, 1)
        swatches = Gtk.Grid()
        swatches.set_column_spacing(6)
        swatches.set_row_spacing(6)
        self.swatches = {}                           # preset hex -> its drawing area
        for i, (name, hex_colour, label) in enumerate(TAG_PRESETS):
            button = Gtk.Button()
            area = Gtk.DrawingArea()
            area.set_size_request(26, 22)
            area.connect("draw", lambda w, cr, h=hex_colour: self.on_draw_swatch(w, cr, h))
            button.add(area)
            button.set_tooltip_text(name)
            button.connect("clicked", lambda _b, h=hex_colour, t=label: self.use_preset(h, t))
            swatches.attach(button, i % 4, i // 4, 1, 1)
            self.swatches[hex_colour] = area
        fields.attach(swatches, 1, 1, 1, 1)

        # the picture of the tag, with the button for any other colour tucked under it
        right = Gtk.Box(orientation=Gtk.Orientation.VERTICAL, spacing=4)
        right.set_valign(Gtk.Align.START)
        main.pack_start(right, False, False, 0)
        self.preview = Gtk.DrawingArea()
        self.preview.set_size_request(self.PREVIEW, self.PREVIEW)
        self.preview.connect("draw", self.on_draw_preview)
        right.pack_start(self.preview, False, False, 0)
        custom = Gtk.Button(label="Custom")
        custom.set_tooltip_text("Choose any colour")
        custom.connect("clicked", lambda _b: self.pick_custom())
        right.pack_start(custom, False, False, 0)

    # ----- what has been entered ------------------------------------------------------------------------
    def tag(self):
        return MoveTag(clean_tag_name(self.name_entry.get_text()), self.colour_hex)

    def set_colour(self, hex_colour):
        rgb = parse_hex_colour(hex_colour)
        if rgb is None:
            return
        self.colour_hex = to_hex(rgb)
        self.preview.queue_draw()
        for area in self.swatches.values():
            area.queue_draw()

    def use_preset(self, hex_colour, label):
        """A preset swatch was clicked: take its colour and put its name in the name box (the name can still
        be changed by hand afterwards)."""
        self.set_colour(hex_colour)
        self.name_entry.set_text(label)

    def pick_custom(self):
        """The full colour picker; the preview follows it, and Cancel there puts the old colour back.  Only the
        colour changes: whatever is in the name box stays."""
        old = self.colour_hex
        picker = ColourPickerDialog(self, "Tag color", old, on_change=self.set_colour)
        self.set_colour(picker.choose() or old)

    # ----- drawing ------------------------------------------------------------------------------------------
    def on_draw_swatch(self, widget, cr, hex_colour):
        alloc = widget.get_allocation()
        draw_swatch(cr, alloc.width, alloc.height, hex_to_unit(hex_colour))
        if hex_colour == self.colour_hex:            # the chosen one: a ring round it
            rounded_rect(cr, 2.5, 2.5, alloc.width - 5, alloc.height - 5, 3)
            cr.set_source_rgba(1.0, 1.0, 1.0, 0.95)
            cr.set_line_width(2)
            cr.stroke_preserve()
            cr.set_source_rgba(0.0, 0.0, 0.0, 0.55)
            cr.set_line_width(0.8)
            cr.stroke()
        return False

    def on_draw_preview(self, widget, cr):
        draw_tag_preview(cr, self.PREVIEW, self.colours, self.images, self.tag())
        return False

    def ask(self):
        self.show_all()
        response = self.run()
        answer = None
        if response == Gtk.ResponseType.OK:
            answer = ("save", self.tag())
        elif response == self.REMOVE:
            answer = ("remove", None)
        self.destroy()
        return answer


class VisualSettingsWindow(Gtk.Window):
    """Pieces, board colours, where the engine lines go, and Light / Dark mode.  Every choice is applied
    at once (the main window is behind it, so you can watch), and remembered."""
    PREVIEW = 56

    def __init__(self, app):
        super().__init__(title="Visual Settings", transient_for=app, destroy_with_parent=True)
        watch_titlebar(self)
        self.app = app
        self.syncing = False
        self.set_resizable(False)
        self.set_border_width(18)
        self.set_position(Gtk.WindowPosition.CENTER_ON_PARENT)
        self.connect("destroy", self.on_destroy)
        self.connect("key-press-event", self.on_key)

        grid = Gtk.Grid()
        grid.set_column_spacing(16)
        grid.set_row_spacing(18)
        self.add(grid)

        # Pieces, with a Dragon beside the list as a preview
        grid.attach(self.caption("Pieces:"), 0, 0, 1, 1)
        self.piece_combo = Gtk.ComboBoxText()
        for name in app.piece_set_names:
            self.piece_combo.append_text(name)
        self.piece_combo.set_active(app.piece_set_names.index(app.piece_set_name))
        self.piece_combo.set_valign(Gtk.Align.CENTER)
        self.piece_combo.connect("changed", self.on_piece_changed)
        grid.attach(self.piece_combo, 1, 0, 1, 1)
        self.piece_preview = self.preview_area(self.on_draw_piece)
        grid.attach(self.piece_preview, 2, 0, 1, 1)

        # Board colors: Classic / Green / Blue / Custom (two clickable swatches), with a 4-square preview
        grid.attach(self.caption("Board colors:"), 0, 1, 1, 1)
        scheme_box = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=8)
        scheme_box.set_valign(Gtk.Align.CENTER)
        self.scheme_combo = Gtk.ComboBoxText()
        for _key, name in SCHEME_CHOICES:
            self.scheme_combo.append_text(name)
        self.scheme_combo.set_active([key for key, _name in SCHEME_CHOICES].index(app.board_scheme))
        self.scheme_combo.connect("changed", self.on_scheme_changed)
        scheme_box.pack_start(self.scheme_combo, False, False, 0)
        self.swatch_buttons, self.swatch_areas = {}, {}
        for which, tip in (("light", "Light squares: click to choose a colour"),
                           ("dark", "Dark squares: click to choose a colour")):
            button, area = self.make_swatch(which, tip)
            scheme_box.pack_start(button, False, False, 0)
            self.swatch_buttons[which], self.swatch_areas[which] = button, area
        grid.attach(scheme_box, 1, 1, 1, 1)
        self.board_preview = self.preview_area(self.on_draw_checker)
        grid.attach(self.board_preview, 2, 1, 1, 1)

        # Custom board only: the colour of the highlight (last move, selected square) and of the marker (dots)
        self.colour_rows = {}                    # which -> (caption, box, swatch button, reset button)
        for row, (which, text, tip) in enumerate((
                ("highlight", "Highlight color:", "Highlight: the last move and the selected square"),
                ("marker", "Marker color:", "Marker: the dots (and X) that show where a piece can go"))):
            caption = self.caption(text)
            box = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=8)
            button, area = self.make_swatch(which, tip + " - click to choose a colour")
            reset = Gtk.Button(label="Reset")
            reset.set_tooltip_text("Back to the default colour")
            reset.connect("clicked", lambda _b, w=which: self.reset_colour(w))
            for widget in (caption, box, reset):
                widget.set_no_show_all(True)
            box.pack_start(button, False, False, 0)
            box.pack_start(reset, False, False, 0)
            grid.attach(caption, 0, 2 + row, 1, 1)
            grid.attach(box, 1, 2 + row, 1, 1)
            self.colour_rows[which] = (caption, box, button, reset)
            self.swatch_areas[which] = area

        # Coordinates (a-h, 1-8): by default they follow the board colours; this forces black / white
        self.contrast_chk = Gtk.CheckButton(label="High contrast coordinates")
        self.contrast_chk.set_tooltip_text("Always write the a-h and 1-8 coordinates in black or white,\n"
                                           "whichever is easier to read on each square")
        self.contrast_chk.set_active(app.high_contrast)
        self.contrast_chk.connect("toggled", self.on_contrast_toggled)
        grid.attach(self.contrast_chk, 1, 4, 2, 1)

        # Engine lines: Top or Bottom
        grid.attach(self.caption("Engine lines:"), 0, 5, 1, 1)
        lines_box = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=16)
        self.radio_top = Gtk.RadioButton.new_with_label_from_widget(None, "Top")
        self.radio_bottom = Gtk.RadioButton.new_with_label_from_widget(self.radio_top, "Bottom")
        self.radio_top.set_tooltip_text("Above the Eval line")
        self.radio_bottom.set_tooltip_text("At the bottom of the window")
        (self.radio_top if app.lines_position == "top" else self.radio_bottom).set_active(True)
        self.radio_top.connect("toggled", lambda b: self.on_lines_position(b, "top"))
        self.radio_bottom.connect("toggled", lambda b: self.on_lines_position(b, "bottom"))
        lines_box.pack_start(self.radio_top, False, False, 0)
        lines_box.pack_start(self.radio_bottom, False, False, 0)
        grid.attach(lines_box, 1, 5, 2, 1)

        # Light / Dark
        grid.attach(self.caption("Appearance:"), 0, 6, 1, 1)
        mode_box = Gtk.Box(orientation=Gtk.Orientation.HORIZONTAL, spacing=12)
        self.switch = ThemeSwitch(app.theme_name == "light", self.on_switch)
        self.switch.widget.set_valign(Gtk.Align.CENTER)
        self.mode_label = Gtk.Label(label=self.mode_text())
        mode_box.pack_start(self.switch.widget, False, False, 0)
        mode_box.pack_start(self.mode_label, False, False, 0)
        grid.attach(mode_box, 1, 6, 2, 1)

        close = Gtk.Button(label="Close")
        close.set_halign(Gtk.Align.END)
        close.connect("clicked", lambda _b: self.destroy())
        grid.attach(close, 0, 7, 3, 1)

    # ----- small builders ---------------------------------------------------------------------------
    @staticmethod
    def caption(text):
        label = Gtk.Label(label=text)
        label.set_xalign(0)
        label.set_valign(Gtk.Align.CENTER)
        return label

    def preview_area(self, draw):
        area = Gtk.DrawingArea()
        area.set_size_request(self.PREVIEW, self.PREVIEW)
        area.set_valign(Gtk.Align.CENTER)
        area.connect("draw", draw)
        return area

    def make_swatch(self, which, tooltip):
        button = Gtk.Button()
        area = Gtk.DrawingArea()
        area.set_size_request(34, 20)
        area.connect("draw", lambda w, cr: self.on_draw_swatch(w, cr, which))
        button.add(area)
        button.set_tooltip_text(tooltip)
        button.connect("clicked", lambda _b: self.pick_colour(which))
        button.set_no_show_all(True)             # only visible while the board is Custom
        area.show()
        return button, area

    def mode_text(self):
        return "Light Mode" if self.app.theme_name == "light" else "Dark Mode"

    def after_show(self):
        """show_all() skips the swatches (they appear only for Custom), so this sets them up."""
        self.update_swatches()

    def update_swatches(self):
        custom = self.app.board_scheme == CUSTOM
        for button in self.swatch_buttons.values():
            if custom:
                button.show()
            else:
                button.hide()
        for which, (caption, box, button, reset) in self.colour_rows.items():
            for widget in (caption, box, button):
                if custom:
                    widget.show()
                else:
                    widget.hide()
            if custom and getattr(self.app, "custom_" + which) is not None:
                reset.show()                      # there is something to go back from
            else:
                reset.hide()

    def refresh_previews(self):
        """The main window changed something: redraw the pictures and make the controls agree."""
        self.syncing = True
        try:
            app = self.app
            if app.piece_set_name in app.piece_set_names:
                self.piece_combo.set_active(app.piece_set_names.index(app.piece_set_name))
            self.scheme_combo.set_active([key for key, _name in SCHEME_CHOICES].index(app.board_scheme))
            (self.radio_top if app.lines_position == "top" else self.radio_bottom).set_active(True)
            self.contrast_chk.set_active(app.high_contrast)
            self.switch.set_light(app.theme_name == "light")
            self.mode_label.set_text(self.mode_text())
        finally:
            self.syncing = False
        self.update_swatches()
        for area in (self.piece_preview, self.board_preview, *self.swatch_areas.values()):
            area.queue_draw()

    # ----- drawing ---------------------------------------------------------------------------------
    def on_draw_piece(self, widget, cr):
        draw_piece_preview(cr, self.PREVIEW, self.app.board_colours, self.app.piece_images)
        return False

    def on_draw_checker(self, widget, cr):
        colours = self.app.board_colours
        custom = self.app.board_scheme == CUSTOM          # the highlight and marker only have a say on Custom
        draw_checker(cr, self.PREVIEW, colours["light"], colours["dark"],
                     colours["mark"] if custom else None, colours["dot"] if custom else None)
        return False

    def on_draw_swatch(self, widget, cr, which):
        alloc = widget.get_allocation()
        draw_swatch(cr, alloc.width, alloc.height, hex_to_unit(self.app.custom_colour_hex(which)))
        return False

    # ----- the controls ----------------------------------------------------------------------------
    def on_piece_changed(self, combo):
        idx = combo.get_active()
        if not self.syncing and 0 <= idx < len(self.app.piece_set_names):
            self.app.use_piece_set(self.app.piece_set_names[idx])

    def on_scheme_changed(self, combo):
        idx = combo.get_active()
        if not self.syncing and 0 <= idx < len(SCHEME_CHOICES):
            self.app.set_board_scheme(SCHEME_CHOICES[idx][0])
            self.update_swatches()

    def on_contrast_toggled(self, chk):
        if not self.syncing:
            self.app.set_high_contrast(chk.get_active())

    def on_lines_position(self, button, position):
        if button.get_active() and not self.syncing:
            self.app.set_lines_position(position)

    def on_switch(self, light):
        self.app.set_theme("light" if light else "dark")
        self.mode_label.set_text(self.mode_text())

    PICKER_TITLES = {"light": "Light squares", "dark": "Dark squares",
                     "highlight": "Highlight color", "marker": "Marker color"}

    def pick_colour(self, which):
        """Open the colour picker for one colour of the Custom board: the light or dark squares, the
        highlight or the marker."""
        app = self.app
        old = app.custom_colour_hex(which)       # what is on the board now (the default look counts as a colour)
        stored = getattr(app, "custom_" + which)  # None = the default look (only the highlight / marker can be)
        picker = ColourPickerDialog(
            self, self.PICKER_TITLES[which], old,
            on_change=lambda hex_colour: app.set_custom_colour(which, hex_colour, commit=False))
        chosen = picker.choose()                 # the board followed the picker; Cancel puts the old colour back
        if chosen and stored is None and which in ("highlight", "marker") and chosen == old:
            chosen = None                        # the default colour picked again: nothing was changed
        if chosen:
            app.set_custom_colour(which, chosen)
        else:
            app.set_custom_colour(which, stored if which in ("highlight", "marker") else old, commit=False)
        self.update_swatches()

    def reset_colour(self, which):
        """The Reset button beside the highlight / marker colour: back to the default look."""
        self.app.set_custom_colour(which, None)
        self.update_swatches()

    def on_key(self, widget, event):
        if event.keyval == Gdk.KEY_Escape:
            self.destroy()
            return True
        return False

    def on_destroy(self, *_):
        if self.app.visual_win is self:
            self.app.visual_win = None


ENGINE_NAMES = ("dragonanga-engine", "stockfish", "fairy-stockfish")

# ---------------------------------------------------------------------------
# Piece picture sets:  pieces/<set name>/<white|black>-<piece>.png
# ---------------------------------------------------------------------------
TOKENS = "Simple tokens"          # the built-in drawn pieces; always available
DEFAULT_PIECE_SET = TOKENS        # set this to e.g. "Handmade" to start with pictures
PIECE_IMAGE_SCALE = 0.92          # picture size as a fraction of the square
PIECE_WORDS = {e: name.lower().replace(" ", "-") for e, (_, name) in PIECE_DISPLAY.items()}
#   {'P': 'soldier', 'I': 'guard', 'E': 'elephant', 'H': 'horse', 'D': 'dragon',
#    'K': 'queen-fairy', 'C': 'king', 'F': 'fairy', 'M': 'minister'}
ALL_PIECE_KEYS = [(color, word) for color in ("white", "black") for word in PIECE_WORDS.values()]


def piece_key(piece):
    """Board letter (engine letter, upper case = White) -> ('white', 'queen-fairy')."""
    return ("white" if piece.isupper() else "black", PIECE_WORDS.get(piece.upper()))


def find_piece_sets(dirs=None):
    """Scan <dir>/pieces/*/ for picture sets.  Returns {set name: {(color, word): file path}}.

    A set's name is its folder name.  File names are matched loosely: 'White-Queen_Fairy.PNG'
    works as well as 'white-queen-fairy.png'.  Folders without any recognised piece are ignored,
    and a set that lacks some pieces is still listed (the missing ones are drawn as tokens)."""
    sets = {}
    for folder in (dirs if dirs is not None else app_dirs()):
        root = os.path.join(folder, "pieces")
        try:
            names = sorted(os.listdir(root), key=str.lower)
        except OSError:
            continue
        for set_name in names:
            path = os.path.join(root, set_name)
            if set_name in sets or not os.path.isdir(path):
                continue
            files = {}
            for fname in sorted(os.listdir(path)):
                stem, ext = os.path.splitext(fname)
                if ext.lower() != ".png":
                    continue
                key = tuple(re.sub(r"[\s_]+", "-", stem.strip().lower()).split("-", 1))
                if key in ALL_PIECE_KEYS:
                    files[key] = os.path.join(path, fname)
            if files:
                sets[set_name] = files
    return sets


def piece_set_report(sets):
    """Plain-text summary of what find_piece_sets() found, with the missing pieces named."""
    if not sets:
        return "No piece sets found. Expected pieces/<set name>/white-soldier.png etc. next to the app."
    lines = []
    for name, files in sets.items():
        missing = [f"{c}-{w}" for c, w in ALL_PIECE_KEYS if (c, w) not in files]
        status = "complete" if not missing else f"missing {len(missing)}: " + ", ".join(missing)
        lines.append(f"{name}: {len(files)} of {len(ALL_PIECE_KEYS)} pieces, {status}")
    return "\n".join(lines)


class PieceImages:
    """The pictures of one set, ready to draw.  Scaled copies are cached per size so the board
    stays fast and looks sharp at any window size."""

    def __init__(self, files):
        self.files = files
        self.originals = {}   # key -> cairo surface, or None if the file could not be read
        self.scaled = {}      # (key, pixels) -> cairo surface

    def _original(self, key):
        if key not in self.originals:
            surface = None
            path = self.files.get(key)
            if path:
                try:
                    surface = cairo.ImageSurface.create_from_png(path)
                except Exception as e:  # unreadable or not really a PNG
                    print(f"[PIECES] cannot read {path}: {e}")
            self.originals[key] = surface
        return self.originals[key]

    def get(self, piece, pixels):
        """Surface (pixels x pixels, transparent) for a board letter, or None -> draw a token."""
        key = piece_key(piece)
        pixels = max(1, int(pixels))
        hit = self.scaled.get((key, pixels))
        if hit is None:
            src = self._original(key)
            if src is None:
                return None
            w, h = src.get_width(), src.get_height()
            if w <= 0 or h <= 0:
                return None
            scale = pixels / float(max(w, h))      # keeps the aspect ratio of non-square pictures
            hit = cairo.ImageSurface(cairo.FORMAT_ARGB32, pixels, pixels)
            ctx = cairo.Context(hit)
            ctx.translate((pixels - w * scale) / 2.0, (pixels - h * scale) / 2.0)
            ctx.scale(scale, scale)
            ctx.set_source_surface(src, 0, 0)
            ctx.get_source().set_filter(cairo.FILTER_BEST)   # smooth down- and up-scaling
            ctx.paint()
            if len(self.scaled) > 400:
                self.scaled.clear()
            self.scaled[(key, pixels)] = hit
        return hit


def app_dirs():
    """Folders searched for the engine that ships with the app (packaged .exe or plain script)."""
    dirs = []
    if getattr(sys, "frozen", False):                 # PyInstaller build
        dirs.append(getattr(sys, "_MEIPASS", None))   # where bundled files are unpacked
        dirs.append(os.path.dirname(sys.executable))  # next to play_dragonanga.exe
    dirs.append(os.path.dirname(os.path.abspath(__file__)))
    return [d for d in dirs if d]


def find_bundled_engine(dirs=None):
    """Path of an engine shipped with the app, or None.  Looks for dragonanga-engine / stockfish
    (+ .exe on Windows) in the app folder and in an 'engine' sub-folder."""
    suffix = ".exe" if os.name == "nt" else ""
    for folder in (dirs if dirs is not None else app_dirs()):
        for sub in ("", "engine"):
            for name in ENGINE_NAMES:
                path = os.path.join(folder, sub, name + suffix)
                if os.path.isfile(path) and (os.name == "nt" or os.access(path, os.X_OK)):
                    return path
    return None


def pick_engine_executable():
    dialog = Gtk.FileChooserDialog(
        title="Select the Dragonanga engine (your compiled Fairy-Stockfish)",
        action=Gtk.FileChooserAction.OPEN,
    )
    dialog.add_buttons(Gtk.STOCK_CANCEL, Gtk.ResponseType.CANCEL, Gtk.STOCK_OPEN, Gtk.ResponseType.OK)
    resp = dialog.run()
    path = dialog.get_filename() if resp == Gtk.ResponseType.OK else None
    dialog.destroy()
    return path


def show_error(text, parent=None):
    extra = {"transient_for": parent} if parent is not None else {}
    dialog = Gtk.MessageDialog(
        message_type=Gtk.MessageType.ERROR, buttons=Gtk.ButtonsType.CLOSE, text=text, **extra)
    watch_titlebar(dialog)
    dialog.run()
    dialog.destroy()


if __name__ == "__main__":
    if "--check-pieces" in sys.argv:       # no window: just report what is in the pieces/ folder
        print(piece_set_report(find_piece_sets()))
        sys.exit(0)
    # Engine: a path given on the command line or in DRAGONANGA_ENGINE, else the one shipped with
    # the app, else ask.
    exe = (sys.argv[1] if len(sys.argv) > 1 else os.environ.get("DRAGONANGA_ENGINE")) \
        or find_bundled_engine() or pick_engine_executable()
    if exe and os.path.isfile(exe):
        try:
            win = DragonangaWindow(exe)
        except OSError as e:
            show_error(f"The engine could not be started:\n{exe}\n\n{e}")
        else:
            win.show_all()
            Gtk.main()
    elif exe:
        show_error(f"Engine not found:\n{exe}")