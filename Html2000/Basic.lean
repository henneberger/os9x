namespace Html2000

/-- 24-bit RGB color (Year 2000 sRGB). -/
structure RGB where
  r : Nat
  g : Nat
  b : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- 32-bit RGBA color from modern CSS computed styles. -/
structure RGBA where
  r : Nat
  g : Nat
  b : Nat
  a : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Per-side 24-bit CSS1 border colors (top, right, bottom, left). -/
structure BorderColors where
  top : RGB
  right : RGB
  bottom : RGB
  left : RGB
  deriving DecidableEq, Repr, BEq, Inhabited

namespace BorderColors
def uniform (c : RGB) : BorderColors := ⟨c, c, c, c⟩
def zero : BorderColors := uniform ⟨0, 0, 0⟩
end BorderColors

/-- Per-side 32-bit RGBA border colors from modern CSS. -/
structure BorderColorsRGBA where
  top : RGBA
  right : RGBA
  bottom : RGBA
  left : RGBA
  deriving DecidableEq, Repr, BEq, Inhabited

namespace BorderColorsRGBA
def uniform (c : RGBA) : BorderColorsRGBA := ⟨c, c, c, c⟩
end BorderColorsRGBA

/-- Box edge widths in pixels (top, right, bottom, left). -/
structure Edges where
  top : Nat
  right : Nat
  bottom : Nat
  left : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

namespace Edges

def zero : Edges := ⟨0, 0, 0, 0⟩

def horiz (e : Edges) : Nat := e.left + e.right

def vert (e : Edges) : Nat := e.top + e.bottom

def isZero (e : Edges) : Bool :=
  e.top == 0 && e.right == 0 && e.bottom == 0 && e.left == 0

end Edges

/-- Horizontal text alignment supported in CSS1 / HTML 4.01. -/
inductive HAlign where
  | left
  | center
  | right
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Modern CSS flexbox main-axis alignment. -/
inductive JustifyContent where
  | start
  | center
  | end
  | spaceBetween
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Vertical alignment supported in HTML 4.01 table cells (`valign`). -/
inductive VAlign where
  | top
  | middle
  | bottom
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Web-safe Year 2000 font families (Microsoft Core Fonts for the Web). -/
inductive FontFamily2000 where
  | verdana
  | georgia
  | courierNew
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Modern CSS display modes supported in ComputedDOM IR. -/
inductive Display where
  | block
  | inline
  | inlineBlock
  | flexRow
  | flexCol
  | grid
  | table
  | tableRow
  | tableCell
  | listItem
  | none
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Modern CSS box-sizing modes. -/
inductive BoxSizing where
  | borderBox
  | contentBox
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Clamp a channel value to `[0, 255]`. -/
def clampByte (n : Nat) : Nat := min n 255

theorem clampByte_le (n : Nat) : clampByte n ≤ 255 := Nat.min_le_right n 255

theorem clampByte_of_le {n : Nat} (h : n ≤ 255) : clampByte n = n := Nat.min_eq_left h

/-- Blend a single foreground channel `fg` with alpha `a` over opaque background `bg`. -/
def blendChannel (fg a bg : Nat) : Nat :=
  ((min a 255) * (min fg 255) + (255 - min a 255) * (min bg 255) + 127) / 255

/-- Alpha-composite an RGBA color over an opaque RGB backdrop. -/
def alphaBlend (fg : RGBA) (bg : RGB) : RGB :=
  { r := blendChannel fg.r fg.a bg.r
  , g := blendChannel fg.g fg.a bg.g
  , b := blendChannel fg.b fg.a bg.b }

/-- Alpha-composite all 4 border sides against a resolved solid backdrop `bg`. -/
def alphaBlendBorders (bc : BorderColorsRGBA) (bg : RGB) : BorderColors :=
  { top := alphaBlend bc.top bg
  , right := alphaBlend bc.right bg
  , bottom := alphaBlend bc.bottom bg
  , left := alphaBlend bc.left bg }

/-- ITU-R BT.601 integer relative luminance in `[0, 255000]`. -/
def rgbLuma (c : RGB) : Nat :=
  299 * clampByte c.r + 587 * clampByte c.g + 114 * clampByte c.b

/-- Absolute luminance separation between two sRGB colors. -/
def lumaDiff (a b : RGB) : Nat :=
  let la := rgbLuma a
  let lb := rgbLuma b
  if la ≥ lb then la - lb else lb - la

/--
Contrast guard for HTML 4.01 / CSS1 degradation: if a stripped CSS3 gradient or
backdrop leaves `fg` nearly indistinguishable from `bg` (`lumaDiff < 35000`),
snap `fg` to readable dark charcoal (`#222222`) or light off-white (`#EEEEEE`).
-/
def ensureReadableContrast (fg bg : RGB) : RGB :=
  if lumaDiff fg bg ≥ 35000 then fg
  else if rgbLuma bg ≥ 128000 then ⟨34, 34, 34⟩
  else ⟨238, 238, 238⟩

theorem ensureReadableContrast_ge (fg bg : RGB) :
    lumaDiff (ensureReadableContrast fg bg) bg ≥ 35000 := by
  unfold ensureReadableContrast
  split
  · assumption
  · unfold lumaDiff rgbLuma clampByte
    have hr : min bg.r 255 ≤ 255 := Nat.min_le_right bg.r 255
    have hg : min bg.g 255 ≤ 255 := Nat.min_le_right bg.g 255
    have hb : min bg.b 255 ≤ 255 := Nat.min_le_right bg.b 255
    split <;> (dsimp only; split <;> omega)

/-- Clamp a CSS line-height percentage into a readable Year 2000 range `[100, 220]`. -/
def clampLineHeightPct (pct : Nat) : Nat :=
  max 100 (min pct 220)

/-- Clamp an explicit pixel box width to the target viewport width (floor 320px). -/
def clampViewportWidth (vp w : Nat) : Nat :=
  min w (max vp 320)

theorem clampViewportWidth_le (vp w : Nat) :
    clampViewportWidth vp w ≤ max vp 320 :=
  Nat.min_le_right w (max vp 320)

/-- Clamp an image's explicit pixel width to `maxW`, proportionally scaling height if present. -/
def scaleImgDims (maxW : Nat) (w h : Option Nat) : Option Nat × Option Nat :=
  match w with
  | some pw =>
    if pw > maxW then
      let scaledH := h.map (fun ph => max 1 ((ph * maxW) / pw))
      (some maxW, scaledH)
    else
      (some pw, h)
  | none => (none, h)

theorem scaleImgDims_bounded (maxW : Nat) (w h : Option Nat) :
    ∀ pw, (scaleImgDims maxW w h).1 = some pw → pw ≤ maxW := by
  intro pw hw
  unfold scaleImgDims at hw
  cases w with
  | none => simp at hw
  | some w0 =>
    dsimp only at hw
    split at hw
    · injection hw with heq; subst heq; exact Nat.le_refl maxW
    · injection hw with heq; subst heq; omega

/-- Clamp a font size in pixels into the safe Year 2000 range `[8, 120]`. -/
def clampFontSize (px : Nat) : { n : Nat // 8 ≤ n ∧ n ≤ 120 } :=
  ⟨max 8 (min px 120), by omega⟩

/-- Lowercase an ASCII uppercase letter; leave all other characters unchanged. -/
def toLowerAsciiChar (c : Char) : Char :=
  if 'A' ≤ c ∧ c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

def toLowerAscii (s : String) : String :=
  String.mk (s.toList.map toLowerAsciiChar)

/-- Check if `needle` occurs as a contiguous sublist of `haystack`. -/
def listStartsWith [BEq α] : List α → List α → Bool
  | _, [] => true
  | [], _ :: _ => false
  | x :: xs, y :: ys => (x == y) && listStartsWith xs ys

def listContainsSublist [BEq α] : List α → List α → Bool
  | [], needle => needle.isEmpty
  | xs@(_ :: tail), needle => listStartsWith xs needle || listContainsSublist tail needle

def containsSubstr (haystack needle : String) : Bool :=
  listContainsSublist haystack.toList needle.toList

/-- Map a modern CSS `font-family` string to a web-safe Year 2000 font family. -/
def mapFontFamily (raw : String) : FontFamily2000 :=
  let s := toLowerAscii raw
  if containsSubstr s "mono" || containsSubstr s "courier" ||
     containsSubstr s "consolas" || containsSubstr s "menlo" ||
     containsSubstr s "code" || containsSubstr s "fira mono" then
    .courierNew
  else if containsSubstr s "georgia" || containsSubstr s "times" ||
          containsSubstr s "palatino" || containsSubstr s "garamond" ||
          containsSubstr s "cambria" ||
          (containsSubstr s "serif" && !containsSubstr s "sans-serif" && !containsSubstr s "sans") then
    .georgia
  else
    .verdana

/-! ### String list helper -/

theorem string_toList_append (a b : String) : (a ++ b).toList = a.toList ++ b.toList := rfl

/-! ### Safe URL Sanitization -/

def isUrlWhitespace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

def dropLeadingUrlSpace : List Char → List Char
  | [] => []
  | c :: cs => if isUrlWhitespace c then dropLeadingUrlSpace cs else c :: cs

def dropTrailingUrlSpace : List Char → List Char
  | [] => []
  | c :: cs =>
    match dropTrailingUrlSpace cs with
    | [] => if isUrlWhitespace c then [] else [c]
    | r => c :: r

def trimUrl (s : String) : String :=
  String.mk (dropTrailingUrlSpace (dropLeadingUrlSpace s.toList))

def listStartsWithCI : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | c :: cs, p :: ps =>
    (toLowerAsciiChar c == toLowerAsciiChar p) && listStartsWithCI cs ps

/-- True iff no `:` occurs before the first `/` (allows relative paths like `foo/bar`). -/
def noColonBeforeSlash : List Char → Bool
  | [] => true
  | c :: cs =>
    if c == '/' then true
    else if c == ':' then false
    else noColonBeforeSlash cs

/-- Core URL safety predicate on an already-trimmed URL string. -/
def isSafeUrlCore (s : String) : Bool :=
  let cs := s.toList
  let nonEmpty := !cs.isEmpty
  let noCtrl := cs.all (fun c => 32 ≤ c.toNat && c.toNat ≠ 127)
  let notJs := !listStartsWithCI cs "javascript:".toList
  let notVbs := !listStartsWithCI cs "vbscript:".toList
  let notData := !listStartsWithCI cs "data:".toList
  let allowedScheme :=
    listStartsWithCI cs "http://".toList ||
    listStartsWithCI cs "https://".toList ||
    listStartsWithCI cs "mailto:".toList ||
    listStartsWithCI cs "/".toList ||
    listStartsWithCI cs "#".toList ||
    noColonBeforeSlash cs
  nonEmpty && noCtrl && notJs && notVbs && notData && allowedScheme

/-- Sanitize an untrusted URL for safe inclusion in HTML 4.01 `href` / `src`. -/
def sanitizeUrl (raw : String) : Option String :=
  let t := trimUrl raw
  if trimUrl t == t && isSafeUrlCore t then some t else none

theorem sanitizeUrl_idempotent {raw u : String} (h : sanitizeUrl raw = some u) :
    sanitizeUrl u = some u := by
  unfold sanitizeUrl at h ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
  split at h
  · rename_i hcond
    injection h with hu
    subst hu
    simp [hcond.1, hcond.2]
  · contradiction

/-- Check whether a character is safe inside CSS1 `url("...")` (printable 7-bit ASCII, no breakout chars). -/
def isCssUrlSafeChar (c : Char) : Bool :=
  33 ≤ c.toNat && c.toNat ≤ 126 &&
  c != '"' && c != '\'' && c != '(' && c != ')' && c != ';' && c != '<' && c != '>' && c != '\\'

/-- Sanitize an untrusted URL for safe inclusion in CSS1 `background-image: url("...")`. -/
def sanitizeCssUrl (raw : String) : Option String :=
  match sanitizeUrl raw with
  | some u => if u.toList.all isCssUrlSafeChar then some u else none
  | none => none

theorem sanitizeCssUrl_safe {raw u : String} (h : sanitizeCssUrl raw = some u) :
    sanitizeUrl u = some u := by
  unfold sanitizeCssUrl at h
  cases hsu : sanitizeUrl raw with
  | none => simp [hsu] at h
  | some v =>
    simp only [hsu] at h
    split at h
    · injection h with huv
      subst huv
      exact sanitizeUrl_idempotent hsu
    · contradiction

theorem sanitizeCssUrl_idempotent {raw u : String} (h : sanitizeCssUrl raw = some u) :
    sanitizeCssUrl u = some u := by
  have hsu := sanitizeCssUrl_safe h
  unfold sanitizeCssUrl at h ⊢
  cases hraw : sanitizeUrl raw with
  | none => simp [hraw] at h
  | some v =>
    simp only [hraw] at h
    split at h
    · rename_i hchars
      injection h with huv
      subst huv
      simp only [hsu, hchars, ↓reduceIte]
    · contradiction

theorem sanitizeCssUrl_chars {raw u : String} (h : sanitizeCssUrl raw = some u) :
    ∀ c ∈ u.toList, isCssUrlSafeChar c = true := by
  unfold sanitizeCssUrl at h
  cases hraw : sanitizeUrl raw with
  | none => simp [hraw] at h
  | some v =>
    simp only [hraw] at h
    split at h
    · rename_i hchars
      injection h with huv
      subst huv
      exact List.all_eq_true.mp hchars
    · contradiction

theorem sanitizeCssUrl_isAscii {raw u : String} (h : sanitizeCssUrl raw = some u) :
    ∀ c ∈ u.toList, c.toNat < 128 := by
  intro c hc
  have hok := sanitizeCssUrl_chars h c hc
  unfold isCssUrlSafeChar at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  omega

theorem sanitizeCssUrl_no_breakout {raw u : String} (h : sanitizeCssUrl raw = some u) :
    ∀ c ∈ u.toList, c ≠ '"' ∧ c ≠ ')' ∧ c ≠ ';' := by
  intro c hc
  have hok := sanitizeCssUrl_chars h c hc
  unfold isCssUrlSafeChar at hok
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hq⟩, _⟩, _⟩, hrp⟩, hsc⟩, _⟩, _⟩, _⟩
  exact ⟨hq, hrp, hsc⟩

theorem sanitizeCssUrl_no_lt {raw u : String} (h : sanitizeCssUrl raw = some u) :
    '<' ∉ u.toList := by
  intro hm
  have hok := sanitizeCssUrl_chars h '<' hm
  simp [isCssUrlSafeChar] at hok

theorem sanitizeCssUrl_no_lparen {raw u : String} (h : sanitizeCssUrl raw = some u) :
    '(' ∉ u.toList := by
  intro hm
  have hok := sanitizeCssUrl_chars h '(' hm
  simp [isCssUrlSafeChar] at hok

theorem sanitizeCssUrl_no_space {raw u : String} (h : sanitizeCssUrl raw = some u) :
    ' ' ∉ u.toList := by
  intro hm
  have hok := sanitizeCssUrl_chars h ' ' hm
  simp [isCssUrlSafeChar] at hok

theorem sanitizeCssUrl_no_semi {raw u : String} (h : sanitizeCssUrl raw = some u) :
    ';' ∉ u.toList := by
  intro hm
  have hok := sanitizeCssUrl_chars h ';' hm
  simp [isCssUrlSafeChar] at hok

theorem sanitizeCssUrl_no_newline {raw u : String} (h : sanitizeCssUrl raw = some u) :
    '\n' ∉ u.toList := by
  intro hm
  have hok := sanitizeCssUrl_chars h '\n' hm
  simp [isCssUrlSafeChar] at hok

theorem dropTrailingUrlSpace_append_nonSpace {pre rest : List Char}
    (hpre : ∀ c ∈ pre, isUrlWhitespace c = false) :
    dropTrailingUrlSpace (pre ++ rest) = pre ++ dropTrailingUrlSpace rest := by
  induction pre with
  | nil => rfl
  | cons c cs ih =>
    have hc : isUrlWhitespace c = false := hpre c (List.Mem.head cs)
    have hcs : ∀ x ∈ cs, isUrlWhitespace x = false :=
      fun x hx => hpre x (List.Mem.tail c hx)
    simp only [List.cons_append, dropTrailingUrlSpace, ih hcs]
    cases dropTrailingUrlSpace rest with
    | nil =>
      cases cs with
      | nil => simp [hc]
      | cons d ds => simp
    | cons r rs =>
      cases cs with
      | nil => simp
      | cons d ds => simp

theorem listStartsWithCI_append_left (pre rest : List Char) :
    listStartsWithCI (pre ++ rest) pre = true := by
  induction pre with
  | nil => simp [listStartsWithCI]
  | cons c cs ih =>
    simp [listStartsWithCI, ih]

theorem sanitizeUrl_rejects_javascript (rest : String) :
    sanitizeUrl ("javascript:" ++ rest) = none := by
  unfold sanitizeUrl trimUrl
  rw [string_toList_append]
  have hlead : dropLeadingUrlSpace ("javascript:".toList ++ rest.toList) =
      "javascript:".toList ++ rest.toList := rfl
  rw [hlead]
  have hnonspace : ∀ c ∈ "javascript:".toList, isUrlWhitespace c = false := by
    decide
  rw [dropTrailingUrlSpace_append_nonSpace hnonspace]
  let t : String := String.mk ("javascript:".toList ++ dropTrailingUrlSpace rest.toList)
  have htList : t.toList = "javascript:".toList ++ dropTrailingUrlSpace rest.toList := rfl
  have hjs : listStartsWithCI t.toList "javascript:".toList = true := by
    rw [htList]
    exact listStartsWithCI_append_left _ _
  have hnotSafe : isSafeUrlCore t = false := by
    unfold isSafeUrlCore
    simp only [hjs, Bool.not_true, Bool.and_false, Bool.false_and]
  show (if (String.mk (dropTrailingUrlSpace (dropLeadingUrlSpace t.toList)) == t && isSafeUrlCore t) = true then some t else none) = none
  simp only [hnotSafe, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

theorem sanitizeUrl_rejects_vbscript (rest : String) :
    sanitizeUrl ("vbscript:" ++ rest) = none := by
  unfold sanitizeUrl trimUrl
  rw [string_toList_append]
  have hlead : dropLeadingUrlSpace ("vbscript:".toList ++ rest.toList) =
      "vbscript:".toList ++ rest.toList := rfl
  rw [hlead]
  have hnonspace : ∀ c ∈ "vbscript:".toList, isUrlWhitespace c = false := by
    decide
  rw [dropTrailingUrlSpace_append_nonSpace hnonspace]
  let t : String := String.mk ("vbscript:".toList ++ dropTrailingUrlSpace rest.toList)
  have htList : t.toList = "vbscript:".toList ++ dropTrailingUrlSpace rest.toList := rfl
  have hvbs : listStartsWithCI t.toList "vbscript:".toList = true := by
    rw [htList]
    exact listStartsWithCI_append_left _ _
  have hnotSafe : isSafeUrlCore t = false := by
    unfold isSafeUrlCore
    simp only [hvbs, Bool.not_true, Bool.and_false, Bool.false_and]
  show (if (String.mk (dropTrailingUrlSpace (dropLeadingUrlSpace t.toList)) == t && isSafeUrlCore t) = true then some t else none) = none
  simp only [hnotSafe, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

theorem sanitizeUrl_rejects_data (rest : String) :
    sanitizeUrl ("data:" ++ rest) = none := by
  unfold sanitizeUrl trimUrl
  rw [string_toList_append]
  have hlead : dropLeadingUrlSpace ("data:".toList ++ rest.toList) =
      "data:".toList ++ rest.toList := rfl
  rw [hlead]
  have hnonspace : ∀ c ∈ "data:".toList, isUrlWhitespace c = false := by
    decide
  rw [dropTrailingUrlSpace_append_nonSpace hnonspace]
  let t : String := String.mk ("data:".toList ++ dropTrailingUrlSpace rest.toList)
  have htList : t.toList = "data:".toList ++ dropTrailingUrlSpace rest.toList := rfl
  have hdata : listStartsWithCI t.toList "data:".toList = true := by
    rw [htList]
    exact listStartsWithCI_append_left _ _
  have hnotSafe : isSafeUrlCore t = false := by
    unfold isSafeUrlCore
    simp only [hdata, Bool.not_true, Bool.and_false, Bool.false_and]
  show (if (String.mk (dropTrailingUrlSpace (dropLeadingUrlSpace t.toList)) == t && isSafeUrlCore t) = true then some t else none) = none
  simp only [hnotSafe, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-! ### 7-bit US-ASCII Specification & Proof Infrastructure -/

/-- A character is strictly 7-bit US-ASCII. -/
def isAsciiChar (c : Char) : Prop := c.toNat < 128

/-- Every character in a string is strictly 7-bit US-ASCII. -/
def isAsciiString (s : String) : Prop := ∀ c ∈ s.toList, c.toNat < 128

theorem isAsciiString_empty : isAsciiString "" := by
  intro c hc
  simp at hc

theorem isAsciiString_mk {cs : List Char} (h : ∀ c ∈ cs, c.toNat < 128) :
    isAsciiString (String.mk cs) := by
  intro c hc
  exact h c hc

theorem isAsciiString_singleton {c : Char} (h : c.toNat < 128) :
    isAsciiString (String.singleton c) := by
  intro x hx
  simp [String.singleton] at hx
  subst hx
  exact h

theorem isAsciiString_append {a b : String} (ha : isAsciiString a) (hb : isAsciiString b) :
    isAsciiString (a ++ b) := by
  intro c hc
  rw [string_toList_append, List.mem_append] at hc
  cases hc with
  | inl h => exact ha c h
  | inr h => exact hb c h

theorem isAsciiString_foldl_append {xs : List String} {acc : String}
    (hacc : isAsciiString acc) (h : ∀ s ∈ xs, isAsciiString s) :
    isAsciiString (xs.foldl (· ++ ·) acc) := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons s ss ih =>
    simp only [List.foldl_cons]
    apply ih (isAsciiString_append hacc (h s (List.Mem.head ss)))
    intro x hx
    exact h x (List.Mem.tail s hx)

theorem isAsciiString_join {xs : List String} (h : ∀ s ∈ xs, isAsciiString s) :
    isAsciiString (String.join xs) :=
  isAsciiString_foldl_append isAsciiString_empty h

/-- Decidable check for `isAsciiString`, useful for proving ASCII on string literals. -/
def isAsciiStringBool (s : String) : Bool :=
  s.toList.all (fun c => decide (c.toNat < 128))

theorem isAsciiString_of_bool {s : String} (h : isAsciiStringBool s = true) :
    isAsciiString s := by
  intro c hc
  unfold isAsciiStringBool at h
  rw [List.all_eq_true] at h
  exact of_decide_eq_true (h c hc)

/-! ### Decimal & Hex ASCII Formatting -/

/-- Decimal digit character for `d ∈ [0, 9]`. -/
def decDigit (d : Nat) : Char :=
  match d with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | 9 => '9'
  | _ => '0'

theorem decDigit_lt_128 (d : Nat) : (decDigit d).toNat < 128 := by
  unfold decDigit
  split <;> decide

theorem decDigit_ne_lt (d : Nat) : decDigit d ≠ '<' := by
  unfold decDigit
  split <;> decide

theorem decDigit_ne_gt (d : Nat) : decDigit d ≠ '>' := by
  unfold decDigit
  split <;> decide

/-- Convert a `Nat` to its decimal ASCII digit list. -/
def natToDecCharsAux : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    let d := decDigit (n % 10)
    if n < 10 then d :: acc
    else natToDecCharsAux fuel (n / 10) (d :: acc)

def natToDec (n : Nat) : String :=
  String.mk (natToDecCharsAux (n + 1) n [])

theorem natToDecCharsAux_all (P : Char → Prop) (hdigit : ∀ d, P (decDigit d)) :
    ∀ fuel n acc, (∀ c ∈ acc, P c) → ∀ c ∈ natToDecCharsAux fuel n acc, P c
  | 0, _, acc, hacc, c, hc => hacc c hc
  | fuel + 1, n, acc, hacc, c, hc => by
    unfold natToDecCharsAux at hc
    have hd : P (decDigit (n % 10)) := hdigit (n % 10)
    split at hc
    · cases hc with
      | head => exact hd
      | tail _ hm => exact hacc c hm
    · apply natToDecCharsAux_all P hdigit fuel (n / 10) (decDigit (n % 10) :: acc)
      · intro x hx
        cases hx with
        | head => exact hd
        | tail _ hm => exact hacc x hm
      · exact hc

theorem natToDec_isAscii (n : Nat) : isAsciiString (natToDec n) := by
  apply isAsciiString_mk
  exact natToDecCharsAux_all (fun c => c.toNat < 128) decDigit_lt_128 (n + 1) n []
    (fun _ h => nomatch h)

theorem natToDec_no_lt (n : Nat) : '<' ∉ (natToDec n).toList := by
  intro h
  have hne := natToDecCharsAux_all (fun c => c ≠ '<') decDigit_ne_lt (n + 1) n []
    (fun _ hm => nomatch hm) '<' h
  exact hne rfl

theorem natToDec_no_gt (n : Nat) : '>' ∉ (natToDec n).toList := by
  intro h
  have hne := natToDecCharsAux_all (fun c => c ≠ '>') decDigit_ne_gt (n + 1) n []
    (fun _ hm => nomatch hm) '>' h
  exact hne rfl

theorem natToDec_only_digits (n : Nat) :
    ∀ c ∈ (natToDec n).toList, '0' ≤ c ∧ c ≤ '9' := by
  have hdig : ∀ d, '0' ≤ decDigit d ∧ decDigit d ≤ '9' := by
    intro d; unfold decDigit; split <;> decide
  exact natToDecCharsAux_all (fun c => '0' ≤ c ∧ c ≤ '9') hdig (n + 1) n []
    (fun _ hm => nomatch hm)

theorem natToDec_no_char (n : Nat) (ch : Char) (h : ¬ ('0' ≤ ch ∧ ch ≤ '9')) :
    ch ∉ (natToDec n).toList := fun hm => h (natToDec_only_digits n ch hm)

/-- Uppercase hexadecimal digit for `n ∈ [0, 15]`. -/
def hexDigit (n : Nat) : Char :=
  match n with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'A' | 11 => 'B'
  | 12 => 'C' | 13 => 'D' | 14 => 'E' | 15 => 'F'
  | _ => '0'

theorem hexDigit_isAscii (n : Nat) : isAsciiChar (hexDigit n) := by
  unfold hexDigit isAsciiChar
  split <;> decide

/-- Format a byte `n` (clamped to `0..255`) as a 2-digit uppercase hex string. -/
def byteToHex (n : Nat) : String :=
  let b := clampByte n
  String.mk [hexDigit (b / 16), hexDigit (b % 16)]

theorem byteToHex_isAscii (n : Nat) : isAsciiString (byteToHex n) := by
  apply isAsciiString_mk
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  cases hc with
  | inl h => subst h; exact hexDigit_isAscii _
  | inr h => subst h; exact hexDigit_isAscii _

/-- Format an RGB color as `#RRGGBB`. -/
def rgbToHex (c : RGB) : String :=
  "#" ++ byteToHex c.r ++ byteToHex c.g ++ byteToHex c.b

theorem rgbToHex_isAscii (c : RGB) : isAsciiString (rgbToHex c) := by
  unfold rgbToHex
  apply isAsciiString_append
  · apply isAsciiString_append
    · apply isAsciiString_append
      · exact isAsciiString_of_bool (by decide)
      · exact byteToHex_isAscii c.r
    · exact byteToHex_isAscii c.g
  · exact byteToHex_isAscii c.b

theorem hexDigit_no_char (n : Nat) (ch : Char)
    (h : ¬ (('0' ≤ ch ∧ ch ≤ '9') ∨ ('A' ≤ ch ∧ ch ≤ 'F'))) :
    hexDigit n ≠ ch := by
  intro heq
  apply h
  rw [← heq]
  unfold hexDigit
  split <;> decide

theorem byteToHex_no_char (n : Nat) (ch : Char)
    (h : ¬ (('0' ≤ ch ∧ ch ≤ '9') ∨ ('A' ≤ ch ∧ ch ≤ 'F'))) :
    ch ∉ (byteToHex n).toList := by
  intro hm
  change ch ∈ [hexDigit (clampByte n / 16), hexDigit (clampByte n % 16)] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  cases hm with
  | inl heq => exact hexDigit_no_char _ ch h heq.symm
  | inr heq => exact hexDigit_no_char _ ch h heq.symm

theorem rgbToHex_no_char (c : RGB) (ch : Char)
    (hhash : ch ≠ '#')
    (hhex : ¬ (('0' ≤ ch ∧ ch ≤ '9') ∨ ('A' ≤ ch ∧ ch ≤ 'F'))) :
    ch ∉ (rgbToHex c).toList := by
  intro hm
  unfold rgbToHex at hm
  simp only [string_toList_append, List.mem_append] at hm
  rcases hm with (((h1 | h2) | h3) | h4)
  · simp at h1; exact hhash h1
  · exact byteToHex_no_char c.r ch hhex h2
  · exact byteToHex_no_char c.g ch hhex h3
  · exact byteToHex_no_char c.b ch hhex h4

/-- Compact CSS1 hex color: `#RGB` when all 3 bytes have repeated hex nibbles, else `#RRGGBB`. -/
def rgbToCssHex (c : RGB) : String :=
  let r := clampByte c.r
  let g := clampByte c.g
  let b := clampByte c.b
  if r / 16 == r % 16 && g / 16 == g % 16 && b / 16 == b % 16 then
    String.mk ['#', hexDigit (r / 16), hexDigit (g / 16), hexDigit (b / 16)]
  else
    rgbToHex c

theorem rgbToCssHex_isAscii (c : RGB) : isAsciiString (rgbToCssHex c) := by
  unfold rgbToCssHex
  dsimp only
  split
  · apply isAsciiString_mk
    intro ch hch
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with rfl | rfl | rfl | rfl
    · decide
    · exact hexDigit_isAscii _
    · exact hexDigit_isAscii _
    · exact hexDigit_isAscii _
  · exact rgbToHex_isAscii c

theorem rgbToCssHex_no_char (c : RGB) (ch : Char)
    (hhash : ch ≠ '#')
    (hhex : ¬ (('0' ≤ ch ∧ ch ≤ '9') ∨ ('A' ≤ ch ∧ ch ≤ 'F'))) :
    ch ∉ (rgbToCssHex c).toList := by
  unfold rgbToCssHex
  dsimp only
  split
  · intro hm
    change ch ∈ ['#', hexDigit _, hexDigit _, hexDigit _] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with heq | heq | heq | heq
    · exact hhash heq
    · exact hexDigit_no_char _ ch hhex heq.symm
    · exact hexDigit_no_char _ ch hhex heq.symm
    · exact hexDigit_no_char _ ch hhex heq.symm
  · exact rgbToHex_no_char c ch hhash hhex

/-! ### Substring Exclusion Helpers -/

theorem listStartsWith_false_of_char_not_mem [BEq α] [LawfulBEq α] {xs needle : List α} {c : α}
    (hc : c ∈ needle) (hnot : c ∉ xs) : listStartsWith xs needle = false := by
  induction xs generalizing needle with
  | nil =>
    cases needle with
    | nil => nomatch hc
    | cons _ _ => rfl
  | cons x xs ih =>
    cases needle with
    | nil => nomatch hc
    | cons n ns =>
      simp only [listStartsWith]
      cases hc with
      | head =>
        have hne : (x == c) = false := by
          simp only [beq_eq_false_iff_ne]
          intro heq
          exact hnot (heq ▸ List.Mem.head xs)
        simp [hne]
      | tail _ hmem =>
        have hnot' : c ∉ xs := fun hm => hnot (List.Mem.tail x hm)
        rw [ih hmem hnot', Bool.and_false]

theorem listContainsSublist_false_of_char_not_mem [BEq α] [LawfulBEq α] {xs needle : List α} {c : α}
    (hc : c ∈ needle) (hnot : c ∉ xs) : listContainsSublist xs needle = false := by
  induction xs with
  | nil =>
    cases needle with
    | nil => nomatch hc
    | cons _ _ => rfl
  | cons x xs ih =>
    have hsw := listStartsWith_false_of_char_not_mem hc hnot
    have hnot' : c ∉ xs := fun hm => hnot (List.Mem.tail x hm)
    simp only [listContainsSublist, hsw, ih hnot', Bool.false_or]

theorem listContainsSublist_no_head_append [BEq α] [LawfulBEq α] {xs ys : List α} {c : α} {ns : List α}
    (hnot : c ∉ xs) :
    listContainsSublist (xs ++ ys) (c :: ns) = listContainsSublist ys (c :: ns) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hne : x ≠ c := fun heq => hnot (heq ▸ List.Mem.head xs)
    have hbeq : (x == c) = false := beq_eq_false_iff_ne.mpr hne
    have hnot' : c ∉ xs := fun hm => hnot (List.Mem.tail x hm)
    simp only [List.cons_append, listContainsSublist, listStartsWith, hbeq, Bool.false_and, Bool.false_or]
    exact ih hnot'

theorem containsSubstr_no_head_append {a b needle : String} {c : Char} {ns : List Char}
    (hnl : needle.toList = c :: ns) (hnot : c ∉ a.toList) :
    containsSubstr (a ++ b) needle = containsSubstr b needle := by
  unfold containsSubstr
  rw [string_toList_append, hnl]
  exact listContainsSublist_no_head_append hnot

theorem containsSubstr_false_of_char_not_mem {haystack needle : String} {c : Char}
    (hc : c ∈ needle.toList) (hnot : c ∉ haystack.toList) :
    containsSubstr haystack needle = false :=
  listContainsSublist_false_of_char_not_mem hc hnot

theorem listStartsWith_append_sep_pub [BEq α] [LawfulBEq α] {xs ys needle : List α} {sep : α}
    (hsep : sep ∉ needle) :
    listStartsWith (xs ++ sep :: ys) needle = listStartsWith xs needle := by
  induction xs generalizing needle with
  | nil =>
    cases needle with
    | nil => rfl
    | cons n ns =>
      have hne : sep ≠ n := fun heq => hsep (heq ▸ List.Mem.head ns)
      simp [listStartsWith, hne]
  | cons x xs ih =>
    cases needle with
    | nil => rfl
    | cons n ns =>
      have hns : sep ∉ ns := fun hm => hsep (List.Mem.tail n hm)
      simp [listStartsWith, ih hns]

theorem listContainsSublist_append_sep_pub [BEq α] [LawfulBEq α] {xs ys needle : List α} {sep : α}
    (hne : needle ≠ []) (hsep : sep ∉ needle) :
    listContainsSublist (xs ++ sep :: ys) needle =
      (listContainsSublist xs needle || listContainsSublist ys needle) := by
  induction xs with
  | nil =>
    cases needle with
    | nil => exact absurd rfl hne
    | cons n ns =>
      have hneq : sep ≠ n := fun heq => hsep (heq ▸ List.Mem.head ns)
      simp [listContainsSublist, listStartsWith, hneq]
  | cons x xs ih =>
    have hsw := listStartsWith_append_sep_pub (xs := x :: xs) (ys := ys) hsep
    simp only [List.cons_append] at hsw
    simp only [List.cons_append, listContainsSublist, hsw, ih, Bool.or_assoc]

theorem containsSubstr_append_sep {a b needle : String} {sep : Char}
    (hne : needle.toList ≠ []) (hsep : sep ∉ needle.toList)
    (ha : containsSubstr a needle = false) (hb : containsSubstr b needle = false) :
    containsSubstr (a ++ String.singleton sep ++ b) needle = false := by
  unfold containsSubstr at ha hb ⊢
  have happ : (a ++ String.singleton sep ++ b).toList = a.toList ++ sep :: b.toList := by
    simp [string_toList_append, String.singleton]
  rw [happ, listContainsSublist_append_sep_pub hne hsep, ha, hb]
  rfl

theorem containsSubstr_append_endsWith_sep {a b needle : String} {sep : Char}
    (hne : needle.toList ≠ []) (hsep : sep ∉ needle.toList)
    (hend : ∃ pre, a.toList = pre ++ [sep])
    (ha : containsSubstr a needle = false) (hb : containsSubstr b needle = false) :
    containsSubstr (a ++ b) needle = false := by
  rcases hend with ⟨pre, hpre⟩
  unfold containsSubstr at ha hb ⊢
  rw [string_toList_append, hpre, List.append_assoc, List.singleton_append,
      listContainsSublist_append_sep_pub hne hsep]
  have hpre_false : listContainsSublist pre needle.toList = false := by
    rw [hpre] at ha
    have h1 := listContainsSublist_append_sep_pub (xs := pre) (ys := []) hne hsep
    simp only [List.singleton_append] at h1
    rw [h1] at ha
    simp only [Bool.or_eq_false_iff] at ha
    exact ha.1
  rw [hpre_false, hb]
  rfl

/-! ### HTML 4.01 Entity & 7-bit ASCII Encoder -/

/-- Encode a single Unicode character into safe 7-bit ASCII HTML 4.01 text. -/
def encodeCharHtml (c : Char) : String :=
  match c.toNat with
  | 38 => "&amp;"
  | 60 => "&lt;"
  | 62 => "&gt;"
  | 34 => "&quot;"
  | 39 => "&#39;"
  | 0x2014 => "&mdash;"
  | 0x2013 => "&ndash;"
  | 0x201C => "&ldquo;"
  | 0x201D => "&rdquo;"
  | 0x2018 => "&lsquo;"
  | 0x2019 => "&rsquo;"
  | 0x00A0 => "&nbsp;"
  | 0x00A9 => "&copy;"
  | 0x2022 => "&bull;"
  | 0x20AC => "&euro;"
  | n =>
    if (32 ≤ n && n ≤ 126) || n == 10 || n == 13 || n == 9 then
      String.singleton c
    else
      "&#" ++ natToDec n ++ ";"

/-- Join a list of strings cleanly by right-fold. -/
def concatStrings : List String → String
  | [] => ""
  | s :: ss => s ++ concatStrings ss

theorem isAsciiString_concatStrings {xs : List String} (h : ∀ s ∈ xs, isAsciiString s) :
    isAsciiString (concatStrings xs) := by
  induction xs with
  | nil => exact isAsciiString_empty
  | cons s ss ih =>
    apply isAsciiString_append
    · exact h s (List.Mem.head ss)
    · exact ih (fun x hx => h x (List.Mem.tail s hx))

/-- Encode an arbitrary Unicode string into strictly 7-bit ASCII HTML 4.01. -/
def encodeHtml (s : String) : String :=
  concatStrings (s.toList.map encodeCharHtml)

theorem encodeCharHtml_isAscii (c : Char) : isAsciiString (encodeCharHtml c) := by
  unfold encodeCharHtml
  split
  · exact isAsciiString_of_bool (by decide)
  · exact isAsciiString_of_bool (by decide)
  · exact isAsciiString_of_bool (by decide)
  · exact isAsciiString_of_bool (by decide)
  · exact isAsciiString_of_bool (by decide)
  · exact isAsciiString_of_bool (by decide)
  · exact isAsciiString_of_bool (by decide)
  · exact isAsciiString_of_bool (by decide)
  · exact isAsciiString_of_bool (by decide)
  · exact isAsciiString_of_bool (by decide)
  · exact isAsciiString_of_bool (by decide)
  · exact isAsciiString_of_bool (by decide)
  · exact isAsciiString_of_bool (by decide)
  · exact isAsciiString_of_bool (by decide)
  · exact isAsciiString_of_bool (by decide)
  · split
    · rename_i hcond
      apply isAsciiString_singleton
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      omega
    · apply isAsciiString_append
      · apply isAsciiString_append
        · exact isAsciiString_of_bool (by decide)
        · exact natToDec_isAscii c.toNat
      · exact isAsciiString_of_bool (by decide)

theorem encodeHtml_isAscii (s : String) : isAsciiString (encodeHtml s) := by
  unfold encodeHtml
  apply isAsciiString_concatStrings
  intro t ht
  rw [List.mem_map] at ht
  rcases ht with ⟨c, _, rfl⟩
  exact encodeCharHtml_isAscii c

theorem encodeCharHtml_no_raw_tags (c : Char) :
    '<' ∉ (encodeCharHtml c).toList ∧ '>' ∉ (encodeCharHtml c).toList := by
  unfold encodeCharHtml
  split
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · rename_i _ hne60 hne62 _ _ _ _ _ _ _ _ _ _ _ _
    split
    · constructor
      · intro hm
        simp [String.singleton] at hm
        have hnat : c.toNat = 60 := by rw [← hm]; rfl
        exact hne60 hnat
      · intro hm
        simp [String.singleton] at hm
        have hnat : c.toNat = 62 := by rw [← hm]; rfl
        exact hne62 hnat
    · constructor
      · intro hm
        rw [string_toList_append, List.mem_append,
            string_toList_append, List.mem_append] at hm
        rcases hm with ((h1 | h2) | h3)
        · exact absurd h1 (by decide)
        · exact natToDec_no_lt c.toNat h2
        · exact absurd h3 (by decide)
      · intro hm
        rw [string_toList_append, List.mem_append,
            string_toList_append, List.mem_append] at hm
        rcases hm with ((h1 | h2) | h3)
        · exact absurd h1 (by decide)
        · exact natToDec_no_gt c.toNat h2
        · exact absurd h3 (by decide)

theorem concatStrings_not_mem {c : Char} {xs : List String}
    (h : ∀ s ∈ xs, c ∉ s.toList) : c ∉ (concatStrings xs).toList := by
  induction xs with
  | nil => simp [concatStrings]
  | cons s ss ih =>
    intro hm
    simp only [concatStrings, string_toList_append, List.mem_append] at hm
    cases hm with
    | inl h1 => exact h s (List.Mem.head ss) h1
    | inr h2 => exact ih (fun x hx => h x (List.Mem.tail s hx)) h2

theorem encodeHtml_no_raw_tags (s : String) :
    '<' ∉ (encodeHtml s).toList ∧ '>' ∉ (encodeHtml s).toList := by
  unfold encodeHtml
  constructor
  · apply concatStrings_not_mem
    intro t ht
    rw [List.mem_map] at ht
    rcases ht with ⟨c, _, rfl⟩
    exact (encodeCharHtml_no_raw_tags c).1
  · apply concatStrings_not_mem
    intro t ht
    rw [List.mem_map] at ht
    rcases ht with ⟨c, _, rfl⟩
    exact (encodeCharHtml_no_raw_tags c).2

end Html2000
