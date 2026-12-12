import Html2000.Basic
import Html2000.ModernIR
import Html2000.MicroJS
import Html2000.Html401

namespace Html2000

/-! ### Phase 1: Lowering Modern ComputedDOM IR -> PreHtml401Doc -/

/-- Check if a string contains only ASCII whitespace characters. -/
def isWhitespaceString (s : String) : Bool :=
  s.toList.all (fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r')

/-- Scale an alpha channel by element opacity (`0..255`). -/
def effectiveAlpha (a opacity : Nat) : Nat :=
  (clampByte a * clampByte opacity) / 255

/-- True iff the element has any non-zero padding or border. -/
def hasPaddingOrBorder (ms : ModernStyle) : Bool :=
  !ms.padding.isZero || !ms.border.isZero

/-- Compute the resolved RGB backdrop and optional CSS1 background-color. -/
def resolveBg (ms : ModernStyle) (ancestorBg : RGB) : RGB × Option RGB :=
  let effA := effectiveAlpha ms.bgColor.a ms.opacity
  if effA == 0 then
    (ancestorBg, none)
  else
    let blended := alphaBlend { ms.bgColor with a := effA } ancestorBg
    (blended, some blended)

/-- Compute effective positive pixel width for non-inline elements. -/
def effectiveWidthPx (ms : ModernStyle) : Option Nat :=
  match ms.widthPx with
  | some w => if w > 0 && ms.display != .inline then some w else none
  | none => none

/-- Compute effective positive pixel height for non-inline elements. -/
def effectiveHeightPx (ms : ModernStyle) : Option Nat :=
  match ms.heightPx with
  | some h => if h > 0 && ms.display != .inline then some h else none
  | none => none

/-- Sanitize an optional modern `bgImage` URL into a proof-carrying CSS1 `SafeCssUrl`. -/
def lowerBgImage (rawOpt : Option String) : Option SafeCssUrl :=
  match rawOpt with
  | some raw =>
    match h : sanitizeCssUrl raw with
    | some u => some ⟨u, sanitizeCssUrl_idempotent h⟩
    | none => none
  | none => none

/--
Build the lowered `Style2000` (and optional outer `.sized` wrapper style when
box-model splitting is required).
-/
def lowerStyle (ms : ModernStyle) (ancestorBg : RGB) (displayNone : Bool := false) :
    RGB × Option Style2000 × Style2000 :=
  let (effBg, bgOpt0) := resolveBg ms ancestorBg
  let bgImgOpt := lowerBgImage ms.bgImage
  let textA := effectiveAlpha ms.textColor.a ms.opacity
  let rawTextRgb := alphaBlend { ms.textColor with a := textA } effBg
  let bgOpt :=
    if bgImgOpt.isSome && bgOpt0.isNone && rgbLuma rawTextRgb > 160000 then
      some ⟨34, 34, 34⟩
    else bgOpt0
  let textRgb :=
    if bgImgOpt.isSome then rawTextRgb
    else ensureReadableContrast rawTextRgb effBg
  let bdrRgba := ms.borderColors.getD (BorderColorsRGBA.uniform ms.borderColor)
  let bdrColors := alphaBlendBorders bdrRgba effBg
  let effW := effectiveWidthPx ms
  let effH :=
    match effectiveHeightPx ms with
    | some h => some h
    | none =>
      if bgImgOpt.isSome then
        match ms.minHeightPx with
        | some mh => if mh > 0 && mh ≤ 650 then some mh else none
        | none => none
      else none
  let baseStyle (box : BoxStyle) (bg : Option RGB) (bgImg : Option SafeCssUrl) (dNone : Bool) : Style2000 :=
    { box := box
    , bgColor := bg
    , bgImage := bgImg
    , textColor := textRgb
    , fontFamily := mapFontFamily ms.fontFamily
    , fontSizePx := clampFontSize ms.fontSizePx
    , bold := ms.fontWeight ≥ 600
    , italic := ms.fontItalic
    , underline := ms.underline
    , uppercase := ms.uppercase
    , lineHeightPct := ms.lineHeightPct.map clampLineHeightPct
    , textAlign := ms.textAlign
    , preformatted := ms.preformatted
    , displayNone := dNone
    , nowrap := ms.nowrap
    , listStyleNone := ms.listStyleNone
    , overflowAuto := ms.preformatted
    , inlineDisplay := ms.display == .inlineBlock && effW.isNone
    , blockDisplay := false }
  match effW with
  | some w =>
    if hasPaddingOrBorder ms then
      let (outerBox, innerBox) :=
        BoxStyle.splitModernBox ms.boxSizing w effH ms.padding ms.border bdrColors ms.margin
      let outerSt := baseStyle outerBox bgOpt bgImgOpt displayNone
      let innerSt := baseStyle innerBox none none false
      (effBg, some outerSt, innerSt)
    else
      let st := baseStyle (.sized (some w) effH ms.margin) bgOpt bgImgOpt displayNone
      (effBg, none, st)
  | none =>
    if hasPaddingOrBorder ms then
      let st := baseStyle (.framed ms.padding ms.border bdrColors ms.margin) bgOpt bgImgOpt displayNone
      (effBg, none, st)
    else
      let st := baseStyle (.sized none effH ms.margin) bgOpt bgImgOpt displayNone
      (effBg, none, st)

/-- Wrap a list of nodes in an outer `.sized` div when box splitting occurred. -/
def wrapSplit (outerOpt : Option Style2000) (nodes : List PreHtml401Node) : List PreHtml401Node :=
  match outerOpt with
  | some outerSt => [.container .div outerSt .empty nodes]
  | none => nodes

/-- Wrap lowered nodes in a 1x1 HTML 4.01 `<table align="left|right|center">` for floats & centering. -/
def wrapFloatOrCenter (ms : ModernStyle) (wrapSt : Style2000) (nodes : List PreHtml401Node) :
    List PreHtml401Node :=
  let tblSt : Style2000 :=
    { wrapSt with box := BoxStyle.default, bgColor := none, bgImage := none, displayNone := false }
  let cellSt : Style2000 :=
    { wrapSt with box := BoxStyle.default, bgColor := none, bgImage := none, displayNone := false }
  let wpx := effectiveWidthPx ms
  match ms.floatSide with
  | some .left =>
    let cell : PreHtml401Cell := .mk ⟨1, by omega⟩ cellSt wpx none none .top false nodes
    [.table tblSt .left 0 0 0 none wpx [.mk [cell]]]
  | some .right =>
    let cell : PreHtml401Cell := .mk ⟨1, by omega⟩ cellSt wpx none none .top false nodes
    [.table tblSt .right 0 0 0 none wpx [.mk [cell]]]
  | _ =>
    if ms.centered && wpx.isSome && ms.display != .inline then
      let cell : PreHtml401Cell := .mk ⟨1, by omega⟩ cellSt wpx none none .top false nodes
      [.table tblSt .center 0 0 0 none wpx [.mk [cell]]]
    else
      nodes

/-- Apply box-model splitting followed by HTML 4.01 float/center wrapping. -/
def wrapBox (ms : ModernStyle) (wrapSt : Style2000) (outerOpt : Option Style2000)
    (nodes : List PreHtml401Node) : List PreHtml401Node :=
  wrapFloatOrCenter ms wrapSt (wrapSplit outerOpt nodes)

/-- Map any modern HTML tag name to a strictly valid HTML 4.01 Transitional container tag. -/
def lowerContainerTag (rawTag : String) : Html401ContainerTag :=
  match toLowerAscii rawTag with
  | "h1" => .h1
  | "h2" => .h2
  | "h3" => .h3
  | "h4" => .h4
  | "h5" => .h5
  | "h6" => .h6
  | "p" => .p
  | "ul" => .ul
  | "ol" => .ol
  | "li" => .li
  | "pre" => .pre
  | "blockquote" => .blockquote
  | "form" => .form
  | "select" => .select
  | "option" => .option
  | "textarea" => .textarea
  | "strong" | "b" => .strong
  | "em" | "i" => .em
  | "code" | "kbd" | "samp" | "var" | "tt" => .code
  | "span" | "label" | "small" | "abbr" | "cite" | "q" | "mark" | "time"
  | "sub" | "sup" | "del" | "ins" | "s" | "u" => .span
  | _ => .div

/-- Lower container tag with display preservation (avoid nesting block/table inside inline `<button>`). -/
def lowerContainerTagWithDisplay (rawTag : String) (disp : Display) : Html401ContainerTag :=
  let base := lowerContainerTag rawTag
  if disp == .inlineBlock then
    match base with
    | .ul | .ol | .form | .select | .option | .textarea | .pre
    | .h1 | .h2 | .h3 | .h4 | .h5 | .h6 | .p => base
    | _ => .span
  else
    base

def lowerFormMethod (raw : Option String) : Html401FormMethod :=
  match raw.map toLowerAscii with
  | some "post" => .post
  | _ => .get

def lowerButtonType (raw : Option String) : Html401ButtonType :=
  match raw.map toLowerAscii with
  | some "reset" => .reset
  | some "button" => .button
  | _ => .submit

def makeContainerAttrs (tag : String) (d : ElementData) : ContainerAttrs :=
  if tag == "select" || tag == "textarea" then
    { name := d.inputName }
  else if tag == "option" then
    { value := d.optionValue, selected := d.optionSelected }
  else
    ContainerAttrs.empty

/-- Map any modern `<input type="...">` to a valid HTML 4.01 `<input>` type. -/
def lowerInputType (raw : Option String) : Html401InputType :=
  match raw.map toLowerAscii with
  | some "password" => .password
  | some "checkbox" => .checkbox
  | some "radio" => .radio
  | some "submit" => .submit
  | some "reset" => .reset
  | some "hidden" => .hidden
  | some "button" => .button
  | _ => .text

/-! ### Uniform Grid Chunking & Flexbox Cell Helpers -/

/-- Pad a partial grid row with `emptyCell` up to `cols` cells. -/
def padRow {α : Type} (cols : Nat) (emptyCell : α) (row : List α) : List α :=
  row ++ List.replicate (cols - row.length) emptyCell

def chunkGridAux {α : Type} (cols : Nat) (h : cols ≥ 1) (emptyCell : α) :
    List α → List (List α)
  | [] => []
  | x :: xs =>
    let all := x :: xs
    padRow cols emptyCell (all.take cols) :: chunkGridAux cols h emptyCell (all.drop cols)
termination_by xs => xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- Chunk `cells` into uniform rows of length `cols` (when `cols ≥ 1`). -/
def chunkGrid {α : Type} (cols : Nat) (emptyCell : α) (cells : List α) : List (List α) :=
  if h : cols ≥ 1 then
    chunkGridAux cols h emptyCell cells
  else
    []

/-- Build a cell style for flex/grid table cells with explicit typography (Netscape 4.7 fix) and horizontal-only gap padding. -/
def makeLayoutCellStyle (parentStyle : Style2000) (gapPx : Nat) : Style2000 :=
  let halfGap := min (gapPx / 2) 12
  { parentStyle with
    box :=
      if halfGap == 0 then BoxStyle.default
      else .framed ⟨0, halfGap, 0, halfGap⟩ Edges.zero BorderColors.zero Edges.zero
    bgColor := none
    bgImage := none
    displayNone := false }

/-- Extract a child's explicit pixel width for layout table cells. -/
def nodeCellWidthPx : ModernNode → Option Nat
  | .text _ => none
  | .elem cd _ => effectiveWidthPx cd.style

/-- Extract a child's `nowrap` flag for layout table cells. -/
def nodeCellNowrap : ModernNode → Bool
  | .text _ => false
  | .elem cd _ => cd.style.nowrap

/-- Update the horizontal alignment of a single table cell without touching its body. -/
def setCellHAlign {C W : Type} (ha : Option HAlign) : Html401CellF C W → Html401CellF C W
  | .mk col cls wp wpct _ va nw body => .mk col cls wp wpct ha va nw body

/-- Update the horizontal alignment of the last cell in a cell list. -/
def setLastCellHAlign {C W : Type} (ha : Option HAlign) :
    List (Html401CellF C W) → List (Html401CellF C W)
  | [] => []
  | [c] => [setCellHAlign ha c]
  | c :: cs => c :: setLastCellHAlign ha cs

/--
For `justify-content: space-between` with `≥ 2` cells:
- For compact 2-item bars (sum of widths `< 650px`, e.g. logo + hamburger or nav + login):
  insert an empty `width="100%"` spacer cell between left-pinned item 1 and right-pinned item 2.
- For wide 2-column layouts (`≥ 650px`, e.g. sidebar + article): preserve explicit column widths
  and avoid forcing `align="right"` on the wide right column.
- For `≥ 3` items: left-align first and right-align last.
-/
def applySpaceBetween {C W : Type} (spacerCell : Html401CellF C W) :
    List (Html401CellF C W) → List (Html401CellF C W)
  | [c1, c2] =>
    match c1, c2 with
    | .mk col1 cls1 w1 _ _ va1 nw1 b1, .mk col2 cls2 w2 _ _ va2 nw2 b2 =>
      let sumW := w1.getD 0 + w2.getD 0
      if sumW < 650 then
        [ .mk col1 cls1 none none (some .left) va1 nw1 b1
        , spacerCell
        , .mk col2 cls2 none none (some .right) va2 nw2 b2 ]
      else
        [ .mk col1 cls1 w1 none (some .left) va1 nw1 b1
        , .mk col2 cls2 w2 none none va2 nw2 b2 ]
  | c1 :: c2 :: rest => setCellHAlign (some .left) c1 :: setLastCellHAlign (some .right) (c2 :: rest)
  | cs => cs

/-! ### Verified Micro-JS Tab Widget Helpers -/

def isTabElem (d : ElementData) : Bool :=
  !isDroppedElement d && d.role == some "tab" && (elemSafeLink d).isEmpty

def isTabPanelElem (d : ElementData) : Bool :=
  !isDroppedElement d && d.role == some "tabpanel" && (elemSafeLink d).isEmpty

def isTabListElem (d : ElementData) : Bool :=
  !isDroppedElement d && d.role == some "tablist" && (elemSafeLink d).isEmpty

def countPanelsOnly : List ModernNode → Nat
  | [] => 0
  | (.elem d _) :: rest =>
    if isDroppedElement d then countPanelsOnly rest
    else if isTabPanelElem d then 1 + countPanelsOnly rest
    else 0
  | (.text s) :: rest =>
    if isWhitespaceString s then countPanelsOnly rest else 0

def countTabsInList : List ModernNode → Nat
  | [] => 0
  | (.elem d _) :: rest =>
    if isDroppedElement d then countTabsInList rest
    else if isTabElem d then 1 + countTabsInList rest
    else countTabsInList rest
  | (.text _) :: rest => countTabsInList rest

def countDirectTabsAndPanels (tabsSoFar : Nat) : List ModernNode → Nat × Nat
  | [] => (tabsSoFar, 0)
  | (.elem d _) :: rest =>
    if isDroppedElement d then countDirectTabsAndPanels tabsSoFar rest
    else if isTabElem d then countDirectTabsAndPanels (tabsSoFar + 1) rest
    else if isTabPanelElem d then (tabsSoFar, 1 + countPanelsOnly rest)
    else (tabsSoFar, 0)
  | (.text s) :: rest =>
    if isWhitespaceString s then countDirectTabsAndPanels tabsSoFar rest
    else (tabsSoFar, 0)

/-- Count matched `(tab, tabpanel)` pairs in a `role="tabs"` container (direct or via `role="tablist"`). -/
def countTabsWidget : List ModernNode → Nat
  | [] => 0
  | (.elem d cs) :: rest =>
    if isDroppedElement d then countTabsWidget rest
    else if isTabElem d then
      let (t, p) := countDirectTabsAndPanels 1 rest
      min t p
    else if isTabListElem d then
      let t := countTabsInList cs
      let p := countPanelsOnly rest
      min t p
    else countTabsWidget rest
  | (.text _) :: rest => countTabsWidget rest

def makeTabTriggerStyle (parentSt : Style2000) (isActive : Bool) : Style2000 :=
  { parentSt with
    box :=
      if isActive then
        .framed ⟨4, 10, 4, 10⟩ ⟨0, 0, 2, 0⟩ (BorderColors.uniform ⟨0, 51, 153⟩) Edges.zero
      else
        .framed ⟨4, 10, 4, 10⟩ Edges.zero BorderColors.zero Edges.zero
    bgColor := none
    bold := isActive
    underline := false
    displayNone := false
    nowrap := true }

def makeTabPanelStyle (parentSt : Style2000) (isActive : Bool) : Style2000 :=
  { parentSt with
    box := .framed ⟨8, 8, 8, 8⟩ Edges.zero BorderColors.zero Edges.zero
    overflowAuto := true
    displayNone := !isActive }

/-- Build an empty vertical gap spacer `<div>` for `flex-direction: column; gap: Npx`. -/
def makeVerticalGapNode (gapPx : Nat) (baseSt : Style2000) : PreHtml401Node :=
  let h := min gapPx 64
  let st : Style2000 :=
    { baseSt with
      box := .sized none (some h) Edges.zero
      bgColor := none
      displayNone := false
      inlineDisplay := false
      blockDisplay := false }
  .container .div st .empty []

/-- Lower `flexCol` children, inserting an empty vertical spacer `<div>` between consecutive non-dropped items. -/
def insertGapBetween (gapNode : PreHtml401Node) : List (List PreHtml401Node) → List PreHtml401Node
  | [] => []
  | [xs] => xs
  | xs :: rest => xs ++ (gapNode :: insertGapBetween gapNode rest)

/-- True iff an `<a>` element is styled as a block/CTA button (needs CSS1 `display: block` for vertical padding). -/
def isBlockLinkStyle (ms : ModernStyle) : Bool :=
  (ms.display == .block || ms.display == .flexCol || ms.display == .flexRow ||
   (ms.display == .inlineBlock && (ms.bgColor.a > 0 || !ms.border.isZero))) &&
  (ms.padding.top > 0 || ms.padding.bottom > 0 || ms.bgColor.a > 0)

/-- Strip text-only CSS properties from non-text elements (`<img>`, `<hr>`) so identical boxes deduplicate cleanly. -/
def stripTextStyle (st : Style2000) : Style2000 :=
  { Style2000.default with
    box := st.box
    bgColor := st.bgColor
    bgImage := st.bgImage
    displayNone := st.displayNone
    inlineDisplay := st.inlineDisplay
    blockDisplay := st.blockDisplay }

/-! ### Mutual Structural Lowering Pass -/

mutual
  /-- Lower a single `ModernNode` into 0 or more `PreHtml401Node`s, threading widget IDs. -/
  def lowerNode (bg : RGB) (nextId : Nat) : ModernNode → List PreHtml401Node × Nat
    | .text val => ([.text val], nextId)
    | .elem d children =>
      if isDroppedElement d then
        ([], nextId)
      else
        let tag := toLowerAscii d.tag
        let (effBg, outerOpt, innerSt) := lowerStyle d.style bg false
        -- 1. Anchor links `<a>`: preserve exact sanitized links, computed underline, and block CTA padding
        if tag == "a" then
          let (kids, id1) := lowerNodes effBg nextId children
          let linkSt :=
            if isBlockLinkStyle d.style then
              { innerSt with blockDisplay := true, inlineDisplay := false }
            else innerSt
          match d.href with
          | some rawHref =>
            match hSafe : sanitizeUrl rawHref with
            | some safeHref =>
              let hIdem : sanitizeUrl safeHref = some safeHref := sanitizeUrl_idempotent hSafe
              (wrapBox d.style linkSt outerOpt [.link safeHref hIdem linkSt kids], id1)
            | none =>
              (wrapBox d.style linkSt outerOpt [.container .span linkSt .empty kids], id1)
          | none =>
            (wrapBox d.style linkSt outerOpt [.container .span linkSt .empty kids], id1)
        -- 1b. Interactive `<form>` with verified proof-carrying `action` and HTML 4.01 `method`
        -- (also preserves horizontal `flexRow` form layout like Amazon's search bar!)
        else if tag == "form" then
          let (kids, id1) :=
            if d.style.display == .flexRow then
              let cellSt := makeLayoutCellStyle innerSt 0
              let (cells, id1) := lowerLayoutCells effBg cellSt d.style.vAlign none nextId children
              let rows := if cells.isEmpty then [] else [.mk cells]
              let tblSt := { innerSt with box := BoxStyle.default, bgColor := none, bgImage := none }
              ([.table tblSt .none 0 0 0 none (effectiveWidthPx d.style) rows], id1)
            else
              lowerNodes effBg nextId children
          match d.formAction with
          | some rawAct =>
            match hSafe : sanitizeUrl rawAct with
            | some safeAct =>
              let hIdem : sanitizeUrl safeAct = some safeAct := sanitizeUrl_idempotent hSafe
              let meth := lowerFormMethod d.formMethod
              (wrapBox d.style innerSt outerOpt [.form safeAct hIdem meth innerSt kids], id1)
            | none =>
              (wrapBox d.style innerSt outerOpt [.container .form innerSt .empty kids], id1)
          | none =>
            (wrapBox d.style innerSt outerOpt [.container .form innerSt .empty kids], id1)
        -- 1c. Interactive `<button>` (proxy click action -> verified `.actionButton`; form submit -> HTML 4.01 `<button>`)
        else if tag == "button" then
          let (kids, id1) := lowerNodes effBg nextId children
          match d.href with
          | some rawClick =>
            match hSafe : sanitizeUrl rawClick with
            | some safeClick =>
              let hIdem : sanitizeUrl safeClick = some safeClick := sanitizeUrl_idempotent hSafe
              (wrapBox d.style innerSt outerOpt [.actionButton safeClick hIdem innerSt kids], id1)
            | none =>
              let bt := lowerButtonType d.buttonType
              (wrapBox d.style innerSt outerOpt [.button bt (d.inputName.getD "") innerSt kids], id1)
          | none =>
            let bt := lowerButtonType d.buttonType
            (wrapBox d.style innerSt outerOpt [.button bt (d.inputName.getD "") innerSt kids], id1)
        -- 2. `<details>` -> Verified Micro-JS ES3 disclosure trigger + panel
        else if tag == "details" then
          let wSpec : WidgetSpec := { id := nextId, kind := .disclosure d.isOpen }
          let (lblNodes, bodyNodes, id1) := lowerDetailsChildren effBg (nextId + 1) children
          let trigStyle := { innerSt with bold := true, displayNone := false }
          let panelStyle :=
            { innerSt with
              box := .framed ⟨6, 8, 6, 12⟩ Edges.zero BorderColors.zero Edges.zero
              displayNone := !d.isOpen }
          let pair : List PreHtml401Node :=
            [ .disclosureTrigger wSpec d.isOpen trigStyle lblNodes
            , .disclosurePanel wSpec panelStyle bodyNodes ]
          (wrapBox d.style innerSt outerOpt pair, id1)
        -- 3. `role="tabs"` -> Verified Micro-JS ES3 tab bar + exclusive tab panels
        else if hTabs : d.role == some "tabs" && countTabsWidget children ≥ 2 then
          let tabCount := countTabsWidget children
          have hge2 : tabCount ≥ 2 := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hTabs
            exact hTabs.2
          let wSpec : WidgetSpec := { id := nextId, kind := .tabGroup tabCount ⟨0, by omega⟩ }
          let (tabNodes, id1) := lowerTabsPre effBg wSpec tabCount innerSt (nextId + 1) children
          (wrapBox d.style innerSt outerOpt [.container .div innerSt .empty tabNodes], id1)
        -- 4. Void elements: `<br>`, `<hr>`, `<img>`, `<input>` (preserve any unexpected children too!)
        else if tag == "br" then
          let (kids, id1) := lowerNodes effBg nextId children
          (.br :: kids, id1)
        else if tag == "hr" then
          let (kids, id1) := lowerNodes effBg nextId children
          let hrSt := stripTextStyle innerSt
          (wrapBox d.style hrSt outerOpt [.hr hrSt] ++ kids, id1)
        else if tag == "img" then
          let (kids, id1) := lowerNodes effBg nextId children
          let altText := d.alt.getD ""
          let imgSt := stripTextStyle innerSt
          match d.src with
          | some rawSrc =>
            match hSafe : sanitizeUrl rawSrc with
            | some safeSrc =>
              let hIdem : sanitizeUrl safeSrc = some safeSrc := sanitizeUrl_idempotent hSafe
              let imgNode : PreHtml401Node := .img safeSrc hIdem altText d.imgWidth d.imgHeight imgSt
              (wrapBox d.style imgSt outerOpt [imgNode] ++ kids, id1)
            | none => (kids, id1)
          | none => (kids, id1)
        else if tag == "input" then
          let (kids, id1) := lowerNodes effBg nextId children
          let ty := lowerInputType d.inputType
          let name := d.inputName.getD ""
          let val := d.inputValue.getD ""
          let ttl := d.placeholder.getD ""
          (wrapBox d.style innerSt outerOpt [.input ty name val ttl d.inputChecked innerSt] ++ kids, id1)
        -- 5. Native HTML tables (zero artificial cellpadding; 100% width when fluid)
        else if tag == "table" || d.style.display == .table then
          let (rows, id1) := lowerTableRows effBg innerSt nextId children
          let bdr := if d.style.border.top > 0 || d.style.border.left > 0 then 1 else 0
          let wpx := effectiveWidthPx d.style
          let wp := if wpx.isNone then some 100 else none
          (wrapBox d.style innerSt outerOpt [.table innerSt .none 0 0 bdr wp wpx rows], id1)
        -- 6. Modern CSS Grid (`gridCols ≥ 2`) -> uniform HTML 4.01 table
        else if d.style.display == .grid && d.style.gridCols ≥ 2 then
          let cellSt := makeLayoutCellStyle innerSt 0
          let (cells, id1) := lowerLayoutCells effBg cellSt d.style.vAlign none nextId children
          let emptyCell : PreHtml401Cell := .mk ⟨1, by omega⟩ cellSt none none none d.style.vAlign false []
          let rows := (chunkGrid d.style.gridCols emptyCell cells).map Html401RowF.mk
          let tableSt := { innerSt with box := BoxStyle.default }
          let wp := if d.style.widthPx.isNone then some 100 else none
          let wpx := effectiveWidthPx d.style
          let cp := min (d.style.gapPx / 2) 6
          (wrapBox d.style innerSt outerOpt [.table tableSt .none cp 0 0 wp wpx rows], id1)
        -- 7. Modern CSS Flexbox Row -> single-row HTML 4.01 table
        else if d.style.display == .flexRow then
          let isNav := tag == "nav" || tag == "header" || d.role == some "navigation"
          let wpx := effectiveWidthPx d.style
          let cellHAlign : Option HAlign :=
            match d.style.justify with
            | .center => some .center
            | .end => some .right
            | _ => none
          let cellSt := makeLayoutCellStyle innerSt d.style.gapPx
          let (rawCells, id1) :=
            lowerLayoutCells effBg cellSt d.style.vAlign cellHAlign nextId children
          let isSingleFluid := rawCells.length ≤ 1 && wpx.isNone
          let wantFull :=
            d.style.justify == .spaceBetween || d.style.justify == .end || isNav || isSingleFluid
          let wp := if wantFull && wpx.isNone then some 100 else none
          let tableAlign : TableAlign :=
            if d.style.floatSide.isSome || isSingleFluid then .none
            else match d.style.justify with
              | .center => .center
              | .end => .right
              | _ => .none
          let spacerCell : PreHtml401Cell :=
            .mk ⟨1, by omega⟩ cellSt none (some 100) none d.style.vAlign false []
          let cells :=
            if d.style.justify == .spaceBetween then applySpaceBetween spacerCell rawCells else rawCells
          let rows := if cells.isEmpty then [] else [.mk cells]
          let tblMinH := match d.style.minHeightPx with
            | some mh => if mh > 0 && mh ≤ 160 then some mh else none
            | none => none
          let tableSt := { innerSt with box := .sized none tblMinH Edges.zero }
          (wrapBox d.style innerSt outerOpt [.table tableSt tableAlign 0 0 0 wp wpx rows], id1)
        -- 8. Standard & HTML5 semantic containers (plus flexCol vertical gaps & clickable proxy widgets)
        else
          let (kids, id1) :=
            if d.style.display == .flexCol && d.style.gapPx > 0 then
              let (chunks, id1) := lowerFlexColChunks effBg nextId children
              (insertGapBetween (makeVerticalGapNode d.style.gapPx innerSt) chunks, id1)
            else
              lowerNodes effBg nextId children
          match d.href with
          | some rawClick =>
            match hSafe : sanitizeUrl rawClick with
            | some safeClick =>
              let hIdem : sanitizeUrl safeClick = some safeClick := sanitizeUrl_idempotent hSafe
              (wrapBox d.style innerSt outerOpt [.actionButton safeClick hIdem innerSt kids], id1)
            | none =>
              let ctag := lowerContainerTagWithDisplay tag d.style.display
              let attrs := makeContainerAttrs tag d
              (wrapBox d.style innerSt outerOpt [.container ctag innerSt attrs kids], id1)
          | none =>
            let ctag := lowerContainerTagWithDisplay tag d.style.display
            let attrs := makeContainerAttrs tag d
            (wrapBox d.style innerSt outerOpt [.container ctag innerSt attrs kids], id1)

  def lowerNodes (bg : RGB) (nextId : Nat) : List ModernNode → List PreHtml401Node × Nat
    | [] => ([], nextId)
    | n :: ns =>
      let (r1, id1) := lowerNode bg nextId n
      let (r2, id2) := lowerNodes bg id1 ns
      (r1 ++ r2, id2)

  /-- Partition `<details>` children into `<summary>` trigger label and panel body in document order. -/
  def lowerDetailsChildren (bg : RGB) (nextId : Nat) :
      List ModernNode → List PreHtml401Node × List PreHtml401Node × Nat
    | [] => ([], [], nextId)
    | (.elem d cs) :: rest =>
      if !isDroppedElement d && toLowerAscii d.tag == "summary" then
        let (lbl, id1) := lowerNode bg nextId (.elem d cs)
        let (body, id2) := lowerNodes bg id1 rest
        (lbl, body, id2)
      else if isDroppedElement d then
        lowerDetailsChildren bg nextId rest
      else
        let (n1, id1) := lowerNode bg nextId (.elem d cs)
        let (n2, id2) := lowerNodes bg id1 rest
        ([], n1 ++ n2, id2)
    | (.text s) :: rest =>
      if isWhitespaceString s then
        let (lbl, body, id1) := lowerDetailsChildren bg nextId rest
        (.text s :: lbl, body, id1)
      else
        let (n2, id1) := lowerNodes bg nextId rest
        ([], .text s :: n2, id1)

  /-- Lower children of a `role="tabs"` container before the tab bar starts. -/
  def lowerTabsPre (bg : RGB) (wSpec : WidgetSpec) (tabCount : Nat) (parentSt : Style2000)
      (nextId : Nat) : List ModernNode → List PreHtml401Node × Nat
    | [] => ([], nextId)
    | (.text s) :: rest =>
      let (r2, id1) := lowerTabsPre bg wSpec tabCount parentSt nextId rest
      (.text s :: r2, id1)
    | (.elem d cs) :: rest =>
      if isDroppedElement d then
        lowerTabsPre bg wSpec tabCount parentSt nextId rest
      else if isTabElem d then
        let (effBg, _, _) := lowerStyle d.style bg false
        let (lbl, id1) := lowerNodes effBg nextId cs
        let trigSt := makeTabTriggerStyle parentSt true
        let cellSt := makeLayoutCellStyle parentSt 0
        let cell0 : PreHtml401Cell :=
          .mk ⟨1, by omega⟩ cellSt none none none .middle true
            [.tabTrigger wSpec 0 tabCount true trigSt lbl]
        let (moreCells, afterNodes, id2) :=
          lowerTabsHeader bg wSpec tabCount parentSt 1 [] id1 rest
        let tabTblSt := { parentSt with box := BoxStyle.default, bgColor := none, displayNone := false }
        let tabBar : PreHtml401Node :=
          .table tabTblSt .none 0 2 0 none none [.mk (cell0 :: moreCells)]
        (tabBar :: afterNodes, id2)
      else if isTabListElem d then
        let (effBg, _, _) := lowerStyle d.style bg false
        let (cells, trailing, id1) :=
          lowerTabListCells effBg wSpec tabCount parentSt 0 [] nextId cs
        let (afterNodes, id2) :=
          lowerTabsPanels bg wSpec tabCount parentSt 0 id1 rest
        let tabTblSt := { parentSt with box := BoxStyle.default, bgColor := none, displayNone := false }
        let barNodes : List PreHtml401Node :=
          if cells.isEmpty then trailing
          else [.table tabTblSt .none 0 2 0 none none [.mk cells]] ++ trailing
        (barNodes ++ afterNodes, id2)
      else
        let (n1, id1) := lowerNode bg nextId (.elem d cs)
        let (n2, id2) := lowerTabsPre bg wSpec tabCount parentSt id1 rest
        (n1 ++ n2, id2)

  /-- Lower remaining direct `role="tab"` triggers, then transition to `role="tabpanel"`s. -/
  def lowerTabsHeader (bg : RGB) (wSpec : WidgetSpec) (tabCount : Nat) (parentSt : Style2000)
      (tabIdx : Nat) (pendingWs : List PreHtml401Node) (nextId : Nat) :
      List ModernNode → List PreHtml401Cell × List PreHtml401Node × Nat
    | [] => ([], pendingWs, nextId)
    | (.text s) :: rest =>
      if isWhitespaceString s then
        lowerTabsHeader bg wSpec tabCount parentSt tabIdx (pendingWs ++ [.text s]) nextId rest
      else
        let (r2, id1) := lowerNodes bg nextId rest
        ([], pendingWs ++ (.text s :: r2), id1)
    | (.elem d cs) :: rest =>
      if isDroppedElement d then
        lowerTabsHeader bg wSpec tabCount parentSt tabIdx pendingWs nextId rest
      else if isTabElem d && tabIdx < tabCount then
        let (effBg, _, _) := lowerStyle d.style bg false
        let (lbl, id1) := lowerNodes effBg nextId cs
        let isAct := tabIdx == 0
        let trigSt := makeTabTriggerStyle parentSt isAct
        let cellSt := makeLayoutCellStyle parentSt 0
        let cell : PreHtml401Cell :=
          .mk ⟨1, by omega⟩ cellSt none none none .middle true
            (pendingWs ++ [.tabTrigger wSpec tabIdx tabCount isAct trigSt lbl])
        let (moreCells, afterNodes, id2) :=
          lowerTabsHeader bg wSpec tabCount parentSt (tabIdx + 1) [] id1 rest
        (cell :: moreCells, afterNodes, id2)
      else if isTabPanelElem d && 0 < tabCount then
        let (effBg, _, panelBaseSt) := lowerStyle d.style bg false
        let (body, id1) := lowerNodes effBg nextId cs
        let panelSt := makeTabPanelStyle panelBaseSt true
        let (restPanels, id2) := lowerTabsPanels bg wSpec tabCount parentSt 1 id1 rest
        ([], pendingWs ++ (.tabPanel wSpec 0 panelSt body :: restPanels), id2)
      else
        let (n1, id1) := lowerNode bg nextId (.elem d cs)
        let (n2, id2) := lowerNodes bg id1 rest
        ([], pendingWs ++ (n1 ++ n2), id2)

  /-- Lower `role="tab"` triggers inside a `role="tablist"` wrapper. -/
  def lowerTabListCells (bg : RGB) (wSpec : WidgetSpec) (tabCount : Nat) (parentSt : Style2000)
      (tabIdx : Nat) (pendingWs : List PreHtml401Node) (nextId : Nat) :
      List ModernNode → List PreHtml401Cell × List PreHtml401Node × Nat
    | [] => ([], pendingWs, nextId)
    | (.text s) :: rest =>
      if isWhitespaceString s then
        lowerTabListCells bg wSpec tabCount parentSt tabIdx (pendingWs ++ [.text s]) nextId rest
      else
        let cellSt := makeLayoutCellStyle parentSt 0
        let cell : PreHtml401Cell :=
          .mk ⟨1, by omega⟩ cellSt none none none .middle false (pendingWs ++ [.text s])
        let (moreCells, trailing, id1) :=
          lowerTabListCells bg wSpec tabCount parentSt tabIdx [] nextId rest
        (cell :: moreCells, trailing, id1)
    | (.elem d cs) :: rest =>
      if isDroppedElement d then
        lowerTabListCells bg wSpec tabCount parentSt tabIdx pendingWs nextId rest
      else if isTabElem d && tabIdx < tabCount then
        let (effBg, _, _) := lowerStyle d.style bg false
        let (lbl, id1) := lowerNodes effBg nextId cs
        let isAct := tabIdx == 0
        let trigSt := makeTabTriggerStyle parentSt isAct
        let cellSt := makeLayoutCellStyle parentSt 0
        let cell : PreHtml401Cell :=
          .mk ⟨1, by omega⟩ cellSt none none none .middle true
            (pendingWs ++ [.tabTrigger wSpec tabIdx tabCount isAct trigSt lbl])
        let (moreCells, trailing, id2) :=
          lowerTabListCells bg wSpec tabCount parentSt (tabIdx + 1) [] id1 rest
        (cell :: moreCells, trailing, id2)
      else
        let (body, id1) := lowerNode bg nextId (.elem d cs)
        let cellSt := makeLayoutCellStyle parentSt 0
        let cell : PreHtml401Cell :=
          .mk ⟨1, by omega⟩ cellSt none none none .middle false (pendingWs ++ body)
        let (moreCells, trailing, id2) :=
          lowerTabListCells bg wSpec tabCount parentSt tabIdx [] id1 rest
        (cell :: moreCells, trailing, id2)

  /-- Lower `role="tabpanel"` elements and any extra trailing children in document order. -/
  def lowerTabsPanels (bg : RGB) (wSpec : WidgetSpec) (tabCount : Nat) (parentSt : Style2000)
      (panelIdx : Nat) (nextId : Nat) : List ModernNode → List PreHtml401Node × Nat
    | [] => ([], nextId)
    | (.text s) :: rest =>
      if isWhitespaceString s then
        let (r2, id1) := lowerTabsPanels bg wSpec tabCount parentSt panelIdx nextId rest
        (.text s :: r2, id1)
      else
        let (r2, id1) := lowerNodes bg nextId rest
        (.text s :: r2, id1)
    | (.elem d cs) :: rest =>
      if isDroppedElement d then
        lowerTabsPanels bg wSpec tabCount parentSt panelIdx nextId rest
      else if isTabPanelElem d && panelIdx < tabCount then
        let (effBg, _, panelBaseSt) := lowerStyle d.style bg false
        let (body, id1) := lowerNodes effBg nextId cs
        let panelSt := makeTabPanelStyle panelBaseSt (panelIdx == 0)
        let (restPanels, id2) :=
          lowerTabsPanels bg wSpec tabCount parentSt (panelIdx + 1) id1 rest
        (.tabPanel wSpec panelIdx panelSt body :: restPanels, id2)
      else
        let (n1, id1) := lowerNode bg nextId (.elem d cs)
        let (n2, id2) := lowerNodes bg id1 rest
        (n1 ++ n2, id2)

  /-- Lower children of a `<table>` into `PreHtml401Row`s, flattening `<thead>`/`<tbody>`/`<tfoot>`. -/
  def lowerTableRows (bg : RGB) (tableSt : Style2000) (nextId : Nat) :
      List ModernNode → List PreHtml401Row × Nat
    | [] => ([], nextId)
    | (.text s) :: rest =>
      let (rs, id1) := lowerTableRows bg tableSt nextId rest
      let cell : PreHtml401Cell := .mk ⟨1, by omega⟩ tableSt none none none .top false [.text s]
      (.mk [cell] :: rs, id1)
    | (.elem d cs) :: rest =>
      if isDroppedElement d then
        lowerTableRows bg tableSt nextId rest
      else
        let tag := toLowerAscii d.tag
        if tag == "thead" || tag == "tbody" || tag == "tfoot" then
          let (r1, id1) := lowerTableRows bg tableSt nextId cs
          let (r2, id2) := lowerTableRows bg tableSt id1 rest
          (r1 ++ r2, id2)
        else if (tag == "tr" || d.style.display == .tableRow) && tag != "a" then
          let (effBg, _, rowSt) := lowerStyle d.style bg false
          let (cells, id1) := lowerRowCells effBg rowSt nextId cs
          let (r2, id2) := lowerTableRows bg tableSt id1 rest
          (.mk cells :: r2, id2)
        else
          let (nodes, id1) := lowerNode bg nextId (.elem d cs)
          let (r2, id2) := lowerTableRows bg tableSt id1 rest
          let cell : PreHtml401Cell := .mk ⟨1, by omega⟩ tableSt none none none .top false nodes
          (.mk [cell] :: r2, id2)

  /-- Lower children of a `<tr>` into `PreHtml401Cell`s with explicit per-cell classes. -/
  def lowerRowCells (bg : RGB) (rowSt : Style2000) (nextId : Nat) :
      List ModernNode → List PreHtml401Cell × Nat
    | [] => ([], nextId)
    | (.text s) :: rest =>
      let (cs2, id1) := lowerRowCells bg rowSt nextId rest
      (.mk ⟨1, by omega⟩ rowSt none none none .top false [.text s] :: cs2, id1)
    | (.elem d cs) :: rest =>
      if isDroppedElement d then
        lowerRowCells bg rowSt nextId rest
      else
        let tag := toLowerAscii d.tag
        if (tag == "td" || tag == "th" || d.style.display == .tableCell) && tag != "a" then
          let (effBg, _, cellSt0) := lowerStyle d.style bg false
          let cellSt := if tag == "th" then { cellSt0 with bold := true } else cellSt0
          let (body, id1) := lowerNodes effBg nextId cs
          let (cs2, id2) := lowerRowCells bg rowSt id1 rest
          let col : { n : Nat // n ≥ 1 } := ⟨max 1 d.colspan, by omega⟩
          let ha := match d.style.textAlign with | .left => none | al => some al
          (.mk col cellSt (effectiveWidthPx d.style) none ha d.style.vAlign d.style.nowrap body :: cs2, id2)
        else
          let (nodes, id1) := lowerNode bg nextId (.elem d cs)
          let (cs2, id2) := lowerRowCells bg rowSt id1 rest
          (.mk ⟨1, by omega⟩ rowSt none none none .top false nodes :: cs2, id2)

  /-- Lower non-dropped children of a `flexRow` or `grid` into layout `PreHtml401Cell`s. -/
  def lowerLayoutCells (bg : RGB) (cellSt : Style2000) (valign : VAlign)
      (cellHAlign : Option HAlign) (nextId : Nat) :
      List ModernNode → List PreHtml401Cell × Nat
    | [] => ([], nextId)
    | n :: ns =>
      if isDroppedNode n then
        lowerLayoutCells bg cellSt valign cellHAlign nextId ns
      else
        let (body, id1) := lowerNode bg nextId n
        let (rest, id2) := lowerLayoutCells bg cellSt valign cellHAlign id1 ns
        (.mk ⟨1, by omega⟩ cellSt (nodeCellWidthPx n) none cellHAlign valign (nodeCellNowrap n) body :: rest, id2)

  /-- Lower non-dropped children of a `flexCol` into per-child chunks for vertical gap insertion. -/
  def lowerFlexColChunks (bg : RGB) (nextId : Nat) :
      List ModernNode → List (List PreHtml401Node) × Nat
    | [] => ([], nextId)
    | n :: ns =>
      if isDroppedNode n then
        lowerFlexColChunks bg nextId ns
      else
        let (chunk, id1) := lowerNode bg nextId n
        let (rest, id2) := lowerFlexColChunks bg id1 ns
        (chunk :: rest, id2)
end

/-- Clamp any explicit `.sized` pixel width in a `Style2000` to `maxW`. -/
def clampStyleWidth (maxW : Nat) (st : Style2000) : Style2000 :=
  { st with box := st.box.clampWidth maxW }

/-- Horizontal padding + border of a `Style2000` (for subtracting cell chrome from inner available width). -/
def styleHorizChrome (st : Style2000) : Nat :=
  match st.box with
  | .framed p bd _ _ => p.horiz + bd.horiz
  | .sized _ _ _ => 0

/-- Count cells in a row that have `widthPx = none`. -/
def countNoneWidthCells {C W : Type} : List (Html401CellF C W) → Nat
  | [] => 0
  | .mk _ _ none _ _ _ _ _ :: rest => 1 + countNoneWidthCells rest
  | .mk _ _ (some _) _ _ _ _ _ :: rest => countNoneWidthCells rest

/-- Scale an explicit cell pixel width so that a row's explicit widths sum to at most `maxW`. -/
def scaleCellWidth (maxW total : Nat) : Option Nat → Option Nat
  | none => none
  | some w =>
    if total > maxW then some (min ((w * maxW) / total) maxW)
    else some (min w maxW)

mutual
  /--
  Phase 1b: structurally clamp every box width, `<table>` width, `<img>` dimension
  (scaling height proportionally), `<td>` width, and row explicit-width sum to `maxW`.
  -/
  def clampNodeWidths (maxW : Nat) : PreHtml401Node → PreHtml401Node
    | .text val => .text val
    | .br => .br
    | .hr cls => .hr (clampStyleWidth maxW cls)
    | .container tag cls attrs cs =>
      let cls' := clampStyleWidth maxW cls
      let innerW := match cls'.box with
        | .sized (some w) _ _ => if w > 0 then min w maxW else maxW
        | _ => maxW
      .container tag cls' attrs (clampNodeWidthsList innerW cs)
    | .link href hSafe cls cs =>
      .link href hSafe (clampStyleWidth maxW cls) (clampNodeWidthsList maxW cs)
    | .form act hSafe meth cls cs =>
      .form act hSafe meth (clampStyleWidth maxW cls) (clampNodeWidthsList maxW cs)
    | .button ty name cls cs =>
      .button ty name (clampStyleWidth maxW cls) (clampNodeWidthsList maxW cs)
    | .actionButton href hSafe cls cs =>
      .actionButton href hSafe (clampStyleWidth maxW cls) (clampNodeWidthsList maxW cs)
    | .img src hSafe alt w h cls =>
      let (w', h') := scaleImgDims maxW w h
      .img src hSafe alt w' h' (clampStyleWidth maxW cls)
    | .input ty name val title chk cls =>
      .input ty name val title chk (clampStyleWidth maxW cls)
    | .table cls al cp cs bdr wp wpx rows =>
      let wpx' := wpx.map (fun w => min w maxW)
      let innerW := match wpx' with
        | some w => if w > 0 then w else maxW
        | none => maxW
      .table (clampStyleWidth maxW cls) al cp cs bdr wp wpx' (clampRowWidthsList innerW rows)
    | .disclosureTrigger w io cls lbl =>
      .disclosureTrigger w io (clampStyleWidth maxW cls) (clampNodeWidthsList maxW lbl)
    | .disclosurePanel w cls cs =>
      .disclosurePanel w (clampStyleWidth maxW cls) (clampNodeWidthsList maxW cs)
    | .tabTrigger w idx cnt act cls lbl =>
      .tabTrigger w idx cnt act (clampStyleWidth maxW cls) (clampNodeWidthsList maxW lbl)
    | .tabPanel w idx cls cs =>
      .tabPanel w idx (clampStyleWidth maxW cls) (clampNodeWidthsList maxW cs)

  def clampNodeWidthsList (maxW : Nat) : List PreHtml401Node → List PreHtml401Node
    | [] => []
    | n :: ns => clampNodeWidths maxW n :: clampNodeWidthsList maxW ns

  def clampRowWidths (maxW : Nat) : PreHtml401Row → PreHtml401Row
    | .mk cells =>
      let total := Html401CellF.explicitWidthSum cells
      let noneCount := countNoneWidthCells cells
      let remW := maxW - min maxW total
      let defaultNoneW :=
        if cells.length ≤ 1 then maxW
        else min maxW (max 120 (remW / max 1 noneCount))
      .mk (clampCellWidthsList maxW total defaultNoneW cells)

  def clampRowWidthsList (maxW : Nat) : List PreHtml401Row → List PreHtml401Row
    | [] => []
    | r :: rs => clampRowWidths maxW r :: clampRowWidthsList maxW rs

  def clampCellWidths (maxW total defaultNoneW : Nat) : PreHtml401Cell → PreHtml401Cell
    | .mk col cls wp wpct ha va nw body =>
      let cls' := clampStyleWidth maxW cls
      let wp' := scaleCellWidth maxW total wp
      let baseW := match wp' with
        | some w => if w > 0 then min w maxW else defaultNoneW
        | none => defaultNoneW
      let chrome := styleHorizChrome cls'
      let cellInnerW := min maxW (if baseW > chrome then baseW - chrome else baseW)
      .mk col cls' wp' wpct ha va nw (clampNodeWidthsList cellInnerW body)

  def clampCellWidthsList (maxW total defaultNoneW : Nat) :
      List PreHtml401Cell → List PreHtml401Cell
    | [] => []
    | c :: cs =>
      clampCellWidths maxW total defaultNoneW c ::
      clampCellWidthsList maxW total defaultNoneW cs
end

/-- Phase 1b: clamp all widths in a `PreHtml401Doc` to `max viewportWidth 320`. -/
def clampPreDocWidths (vp : Nat) (pre : PreHtml401Doc) : PreHtml401Doc :=
  { pre with body := clampNodeWidthsList (max vp 320) pre.body }

/-- True iff a `BoxStyle` has no border and no explicit height (safe to prune when empty). -/
def isEmptyPrunableBox : BoxStyle → Bool
  | .sized _ none _ => true
  | .sized _ (some 0) _ => true
  | .sized _ (some _) _ => false
  | .framed _ bd _ _ => bd.isZero

/-- True iff a `PreHtml401Node` is already a block-level element (safe to unwrap an unstyled `<div>` around it). -/
def isBlockNode : PreHtml401Node → Bool
  | .container .div _ _ _ => true
  | .container .p _ _ _ => true
  | .container .h1 _ _ _ => true
  | .container .h2 _ _ _ => true
  | .container .h3 _ _ _ => true
  | .container .h4 _ _ _ => true
  | .container .h5 _ _ _ => true
  | .container .h6 _ _ _ => true
  | .container .ul _ _ _ => true
  | .container .ol _ _ _ => true
  | .container .pre _ _ _ => true
  | .container .blockquote _ _ _ => true
  | .container .form _ _ _ => true
  | .form _ _ _ _ _ => true
  | .table _ _ _ _ _ _ _ _ => true
  | _ => false

/-- True iff an empty `<div>`/`<span>` has zero visual appearance or DOM attributes. -/
def isNoopEmptyContainer (tag : Html401ContainerTag) (cls : Style2000) (attrs : ContainerAttrs) : Bool :=
  (tag == .div || tag == .span) &&
  attrs == ContainerAttrs.empty &&
  cls.bgColor.isNone && cls.bgImage.isNone &&
  isEmptyPrunableBox cls.box

/-- True iff a `<div>` wrapper adds no box geometry, background, overflow, or DOM attributes. -/
def isNoopDivWrapper (tag : Html401ContainerTag) (cls : Style2000) (attrs : ContainerAttrs) : Bool :=
  tag == .div &&
  attrs == ContainerAttrs.empty &&
  cls.box == BoxStyle.default &&
  cls.bgColor.isNone && cls.bgImage.isNone &&
  !cls.displayNone && !cls.overflowAuto && !cls.inlineDisplay

mutual
  /--
  Phase 1c: verified AST pruning pass that eliminates empty invisible `<div>`/`<span>`
  containers and collapses unstyled single-child `<div>` wrappers around block elements.
  Preserves `visibleTexts`, `links`, `allUrls`, and `allWidthsBounded` identically.
  -/
  def pruneNode : PreHtml401Node → List PreHtml401Node
    | .text val => [.text val]
    | .br => [.br]
    | .hr cls => [.hr cls]
    | .container tag cls attrs cs =>
      let cs' := pruneNodes cs
      match cs' with
      | [] =>
        if isNoopEmptyContainer tag cls attrs then []
        else [.container tag cls attrs []]
      | [single] =>
        if isNoopDivWrapper tag cls attrs && isBlockNode single then [single]
        else [.container tag cls attrs [single]]
      | _ => [.container tag cls attrs cs']
    | .link href hSafe cls cs => [.link href hSafe cls (pruneNodes cs)]
    | .form act hSafe meth cls cs => [.form act hSafe meth cls (pruneNodes cs)]
    | .button ty name cls cs => [.button ty name cls (pruneNodes cs)]
    | .actionButton href hSafe cls cs => [.actionButton href hSafe cls (pruneNodes cs)]
    | .img src hSafe alt w h cls => [.img src hSafe alt w h cls]
    | .input ty name val title chk cls => [.input ty name val title chk cls]
    | .table cls al cp cs bdr wp wpx rows =>
      [.table cls al cp cs bdr wp wpx (pruneRows rows)]
    | .disclosureTrigger w io cls lbl => [.disclosureTrigger w io cls (pruneNodes lbl)]
    | .disclosurePanel w cls cs => [.disclosurePanel w cls (pruneNodes cs)]
    | .tabTrigger w idx cnt act cls lbl => [.tabTrigger w idx cnt act cls (pruneNodes lbl)]
    | .tabPanel w idx cls cs => [.tabPanel w idx cls (pruneNodes cs)]

  def pruneNodes : List PreHtml401Node → List PreHtml401Node
    | [] => []
    | n :: ns => pruneNode n ++ pruneNodes ns

  def pruneRow : PreHtml401Row → PreHtml401Row
    | .mk cells => .mk (pruneCells cells)

  def pruneRows : List PreHtml401Row → List PreHtml401Row
    | [] => []
    | r :: rs => pruneRow r :: pruneRows rs

  def pruneCell : PreHtml401Cell → PreHtml401Cell
    | .mk col cls wp wpct ha va nw body => .mk col cls wp wpct ha va nw (pruneNodes body)

  def pruneCells : List PreHtml401Cell → List PreHtml401Cell
    | [] => []
    | c :: cs => pruneCell c :: pruneCells cs
end

/-- Phase 1c wrapper on `PreHtml401Doc`. -/
def prunePreDoc (pre : PreHtml401Doc) : PreHtml401Doc :=
  { pre with body := pruneNodes pre.body }

/-- Phase 1 entry point: lower, viewport-clamp, and prune a `ModernDoc` to a `PreHtml401Doc`. -/
def lowerDoc (doc : ModernDoc) : PreHtml401Doc :=
  let bodyBg := alphaBlend doc.bodyBg ⟨255, 255, 255⟩
  let (body, _) := lowerNodes bodyBg 0 doc.body
  prunePreDoc
    (clampPreDocWidths doc.viewportWidth
      { title := doc.title
      , bodyBg := bodyBg
      , bodyMargin := doc.bodyMargin
      , bodyPadding := doc.bodyPadding
      , body := body })

/-! ### Phase 2: Stylesheet & Widget Deduplication + Proof-Carrying Interning -/

def dedupListAux {α : Type} [DecidableEq α] : List α → List α → List α
  | [], acc => acc.reverse
  | x :: xs, acc =>
    if x ∈ acc then dedupListAux xs acc
    else dedupListAux xs (x :: acc)

/-- Deduplicate a list while preserving first-occurrence order. -/
def dedupList {α : Type} [DecidableEq α] (xs : List α) : List α :=
  dedupListAux xs []

theorem mem_dedupListAux {α : Type} [DecidableEq α] (xs acc : List α) (y : α) :
    y ∈ dedupListAux xs acc ↔ y ∈ xs ∨ y ∈ acc := by
  induction xs generalizing acc with
  | nil => simp [dedupListAux]
  | cons x xs ih =>
    unfold dedupListAux
    split
    · rename_i hx
      rw [ih acc]
      constructor
      · rintro (h | h)
        · exact Or.inl (List.Mem.tail x h)
        · exact Or.inr h
      · rintro (h | h)
        · cases h with
          | head => exact Or.inr hx
          | tail _ hm => exact Or.inl hm
        · exact Or.inr h
    · rw [ih (x :: acc)]
      simp only [List.mem_cons]
      constructor
      · rintro (h | h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      · rintro ((h | h) | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)

theorem mem_dedupList {α : Type} [DecidableEq α] (xs : List α) (y : α) :
    y ∈ dedupList xs ↔ y ∈ xs := by
  unfold dedupList
  rw [mem_dedupListAux]
  simp

private theorem nodup_reverse {α : Type} {xs : List α} (h : xs.Nodup) : xs.reverse.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [List.reverse_cons]
    refine List.pairwise_append.mpr ⟨ih h.2, List.pairwise_singleton _ x, ?_⟩
    intro a ha b hb heq
    simp only [List.mem_singleton] at hb
    subst hb; subst heq
    exact h.1 (List.mem_reverse.mp ha)

theorem dedupListAux_nodup {α : Type} [DecidableEq α] :
    ∀ (xs acc : List α), acc.Nodup → (dedupListAux xs acc).Nodup
  | [], acc, hacc => by
    unfold dedupListAux
    exact nodup_reverse hacc
  | x :: xs, acc, hacc => by
    unfold dedupListAux
    split
    · exact dedupListAux_nodup xs acc hacc
    · rename_i hnot
      exact dedupListAux_nodup xs (x :: acc) (List.nodup_cons.mpr ⟨hnot, hacc⟩)

theorem dedupList_nodup {α : Type} [DecidableEq α] (xs : List α) :
    (dedupList xs).Nodup :=
  dedupListAux_nodup xs [] List.nodup_nil

/-- Proof-carrying index lookup returning `i : Fin xs.length` with `xs[i] = x`. -/
def findFinIdx {α : Type} [DecidableEq α] :
    (xs : List α) → (x : α) → x ∈ xs → { i : Fin xs.length // xs[i] = x }
  | [], _, h => nomatch h
  | y :: ys, x, h =>
    if hxy : y = x then
      ⟨⟨0, Nat.zero_lt_succ _⟩, hxy⟩
    else
      have hmem : x ∈ ys := by
        cases h with
        | head => exact absurd rfl hxy
        | tail _ hm => exact hm
      let ⟨i, hi⟩ := findFinIdx ys x hmem
      ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, hi⟩

/-- Phase 2 entry point: intern styles & widgets into bounded `Fin` references. -/
def internDoc (pre : PreHtml401Doc) : Html401Doc :=
  let styleList := dedupList (Html401NodeF.usedClassesList pre.body)
  let widgetList := dedupList (Html401NodeF.usedWidgetsList pre.body)
  let sheet : Stylesheet := styleList.toArray
  let microJS : MicroProgram := ⟨widgetList.toArray⟩
  let fc : (s : Style2000) → s ∈ styleList → Fin sheet.size :=
    fun s hs => (findFinIdx styleList s hs).val.cast List.size_toArray.symm
  let fw : (w : WidgetSpec) → w ∈ widgetList → Fin microJS.widgets.size :=
    fun w hw => (findFinIdx widgetList w hw).val.cast List.size_toArray.symm
  let body :=
    Html401NodeF.resolveList styleList widgetList fc fw pre.body
      (fun c hm => (mem_dedupList _ c).mpr hm)
      (fun w hm => (mem_dedupList _ w).mpr hm)
  { title := pre.title
  , bodyBg := pre.bodyBg
  , bodyMargin := pre.bodyMargin
  , bodyPadding := pre.bodyPadding
  , sheet := sheet
  , microJS := microJS
  , body := body }

/-- Full verified compiler: Modern ComputedDOM IR -> HTML 4.01 Transitional + CSS1 + Micro-JS ES3. -/
def compile (doc : ModernDoc) : Html401Doc :=
  internDoc (lowerDoc doc)

/-! ### Transformation Totality Statistics -/

/-- Comprehensive coverage statistics across every Year-2000 transformation pass. -/
structure TransformStats where
  totalNodes : Nat := 0
  droppedHiddenOrScript : Nat := 0
  html5SemanticLowered : Nat := 0
  flexRowToTable : Nat := 0
  gridToTable : Nat := 0
  floatToTable : Nat := 0
  centeredToTable : Nat := 0
  boxModelSplits : Nat := 0
  alphaBlends : Nat := 0
  modernInputsLowered : Nat := 0
  unsafeLinksDropped : Nat := 0
  disclosureWidgets : Nat := 0
  tabWidgets : Nat := 0
  imagesPreserved : Nat := 0
  deriving DecidableEq, Repr, BEq, Inhabited

namespace TransformStats

def add (a b : TransformStats) : TransformStats :=
  { totalNodes := a.totalNodes + b.totalNodes
  , droppedHiddenOrScript := a.droppedHiddenOrScript + b.droppedHiddenOrScript
  , html5SemanticLowered := a.html5SemanticLowered + b.html5SemanticLowered
  , flexRowToTable := a.flexRowToTable + b.flexRowToTable
  , gridToTable := a.gridToTable + b.gridToTable
  , floatToTable := a.floatToTable + b.floatToTable
  , centeredToTable := a.centeredToTable + b.centeredToTable
  , boxModelSplits := a.boxModelSplits + b.boxModelSplits
  , alphaBlends := a.alphaBlends + b.alphaBlends
  , modernInputsLowered := a.modernInputsLowered + b.modernInputsLowered
  , unsafeLinksDropped := a.unsafeLinksDropped + b.unsafeLinksDropped
  , disclosureWidgets := a.disclosureWidgets + b.disclosureWidgets
  , tabWidgets := a.tabWidgets + b.tabWidgets
  , imagesPreserved := a.imagesPreserved + b.imagesPreserved }

def toJsonString (s : TransformStats) : String :=
  "{" ++
  "\"totalNodes\":" ++ natToDec s.totalNodes ++ "," ++
  "\"droppedHiddenOrScript\":" ++ natToDec s.droppedHiddenOrScript ++ "," ++
  "\"html5SemanticLowered\":" ++ natToDec s.html5SemanticLowered ++ "," ++
  "\"flexRowToTable\":" ++ natToDec s.flexRowToTable ++ "," ++
  "\"gridToTable\":" ++ natToDec s.gridToTable ++ "," ++
  "\"floatToTable\":" ++ natToDec s.floatToTable ++ "," ++
  "\"centeredToTable\":" ++ natToDec s.centeredToTable ++ "," ++
  "\"boxModelSplits\":" ++ natToDec s.boxModelSplits ++ "," ++
  "\"alphaBlends\":" ++ natToDec s.alphaBlends ++ "," ++
  "\"modernInputsLowered\":" ++ natToDec s.modernInputsLowered ++ "," ++
  "\"unsafeLinksDropped\":" ++ natToDec s.unsafeLinksDropped ++ "," ++
  "\"disclosureWidgets\":" ++ natToDec s.disclosureWidgets ++ "," ++
  "\"tabWidgets\":" ++ natToDec s.tabWidgets ++ "," ++
  "\"imagesPreserved\":" ++ natToDec s.imagesPreserved ++
  "}"

end TransformStats

private def isHtml5SemanticTag (tag : String) : Bool :=
  ["header", "nav", "main", "article", "section", "aside", "footer",
   "figure", "figcaption", "mark", "time", "summary", "dialog",
   "hgroup", "search", "output", "progress", "meter", "picture", "details"].contains tag

private def isHtml401InputTypeStr (s : String) : Bool :=
  ["text", "password", "checkbox", "radio", "submit", "reset", "hidden", "button"].contains s

private def hasTranslucentBorderColors (bc : BorderColorsRGBA) : Bool :=
  (0 < bc.top.a && bc.top.a < 255) ||
  (0 < bc.right.a && bc.right.a < 255) ||
  (0 < bc.bottom.a && bc.bottom.a < 255) ||
  (0 < bc.left.a && bc.left.a < 255)

private def hasTranslucentAlpha (ms : ModernStyle) : Bool :=
  (0 < ms.bgColor.a && ms.bgColor.a < 255) ||
  (0 < ms.textColor.a && ms.textColor.a < 255) ||
  (0 < ms.borderColor.a && ms.borderColor.a < 255) ||
  (match ms.borderColors with | some bc => hasTranslucentBorderColors bc | none => false) ||
  ms.opacity < 255

mutual
  def collectNodeStats : ModernNode → TransformStats
    | .text _ => { totalNodes := 1 }
    | .elem d children =>
      if isDroppedElement d then
        { totalNodes := 1 + ModernNode.nodeCountList children
        , droppedHiddenOrScript := 1 }
      else
        let tag := toLowerAscii d.tag
        let childStats := collectNodeListStats children
        let isA := tag == "a"
        let isForm := tag == "form"
        let isButton := tag == "button"
        let isDetails := tag == "details"
        let isTabs :=
          !isA && !isForm && !isButton && !isDetails &&
          d.role == some "tabs" && countTabsWidget children ≥ 2
        let isVoid := tag == "br" || tag == "hr" || tag == "img" || tag == "input"
        let isTbl := tag == "table" || d.style.display == .table
        let isGrid :=
          !isA && !isForm && !isButton && !isDetails && !isTabs && !isVoid && !isTbl &&
          d.style.display == .grid && d.style.gridCols ≥ 2
        let isFlexRow :=
          !isA && !isForm && !isButton && !isDetails && !isTabs && !isVoid && !isTbl && !isGrid &&
          d.style.display == .flexRow
        let isFloat := d.style.floatSide == some .left || d.style.floatSide == some .right
        let isCentered :=
          !isFloat && d.style.centered && d.style.widthPx.isSome && d.style.display != .inline
        let isSplit := (effectiveWidthPx d.style).isSome && hasPaddingOrBorder d.style
        let isModernInput :=
          tag == "input" &&
          match d.inputType.map toLowerAscii with
          | some ty => !isHtml401InputTypeStr ty
          | none => false
        let isUnsafeLink :=
          isA &&
          match d.href with
          | some h => (sanitizeUrl h).isNone
          | none => false
        let isImgPreserved :=
          tag == "img" &&
          match d.src with
          | some s => (sanitizeUrl s).isSome
          | none => false
        let selfStats : TransformStats :=
          { totalNodes := 1
          , html5SemanticLowered := if isHtml5SemanticTag tag then 1 else 0
          , flexRowToTable := if isFlexRow then 1 else 0
          , gridToTable := if isGrid then 1 else 0
          , floatToTable := if isFloat then 1 else 0
          , centeredToTable := if isCentered then 1 else 0
          , boxModelSplits := if isSplit then 1 else 0
          , alphaBlends := if hasTranslucentAlpha d.style then 1 else 0
          , modernInputsLowered := if isModernInput then 1 else 0
          , unsafeLinksDropped := if isUnsafeLink then 1 else 0
          , disclosureWidgets := if isDetails then 1 else 0
          , tabWidgets := if isTabs then 1 else 0
          , imagesPreserved := if isImgPreserved then 1 else 0 }
        TransformStats.add selfStats childStats

  def collectNodeListStats : List ModernNode → TransformStats
    | [] => {}
    | n :: ns => TransformStats.add (collectNodeStats n) (collectNodeListStats ns)
end

/-- Collect comprehensive Year-2000 transformation coverage statistics over `doc`. -/
def collectTransformStats (doc : ModernDoc) : TransformStats :=
  let bodyStats := collectNodeListStats doc.body
  let bgBlend := if 0 < doc.bodyBg.a && doc.bodyBg.a < 255 then 1 else 0
  { bodyStats with alphaBlends := bodyStats.alphaBlends + bgBlend }

/-! ### Verified 7-bit US-ASCII Serializer (HTML 4.01 Transitional + Safe CSS1) -/

def serializeFontFamily : FontFamily2000 → String
  | .verdana => "Arial, Helvetica, Verdana, sans-serif"
  | .georgia => "Georgia, \"Times New Roman\", Times, serif"
  | .courierNew => "\"Courier New\", Courier, monospace"

def serializeHAlign : HAlign → String
  | .left => "left"
  | .center => "center"
  | .right => "right"

def serializeVAlign : VAlign → String
  | .top => "top"
  | .middle => "middle"
  | .bottom => "bottom"

def serializeTableAlign : TableAlign → String
  | .none => ""
  | .left => " align=\"left\""
  | .center => " align=\"center\""
  | .right => " align=\"right\""

def serializePx (n : Nat) : String :=
  if n == 0 then "0" else natToDec n ++ "px"

def serializeEdges (e : Edges) : String :=
  if e.top == e.right && e.right == e.bottom && e.bottom == e.left then
    serializePx e.top
  else if e.top == e.bottom && e.left == e.right then
    serializePx e.top ++ " " ++ serializePx e.right
  else
    serializePx e.top ++ " " ++ serializePx e.right ++ " " ++
    serializePx e.bottom ++ " " ++ serializePx e.left

def serializeBorderSide (side : String) (px : Nat) (color : RGB) : String :=
  if px == 0 then ""
  else "border-" ++ side ++ ":" ++ natToDec px ++ "px solid " ++ rgbToCssHex color ++ ";"

def serializeBoxStyle : BoxStyle → String
  | .sized w h m =>
    let ws := match w with
      | some px => if px > 0 then "width:" ++ natToDec px ++ "px;" else ""
      | none => ""
    let hs := match h with
      | some px => if px > 0 then "height:" ++ natToDec px ++ "px;" else ""
      | none => ""
    let ms := if m.isZero then "" else "margin:" ++ serializeEdges m ++ ";"
    ws ++ hs ++ ms
  | .framed p bd bdc m =>
    let ps := if p.isZero then "" else "padding:" ++ serializeEdges p ++ ";"
    let bs :=
      serializeBorderSide "top" bd.top bdc.top ++
      serializeBorderSide "right" bd.right bdc.right ++
      serializeBorderSide "bottom" bd.bottom bdc.bottom ++
      serializeBorderSide "left" bd.left bdc.left
    let ms := if m.isZero then "" else "margin:" ++ serializeEdges m ++ ";"
    ps ++ bs ++ ms

def serializeStyleRule (idx : Nat) (st : Style2000) : String :=
  let ff := if st.fontFamily == .verdana then "" else "font-family:" ++ serializeFontFamily st.fontFamily ++ ";"
  let bg := match st.bgColor with
    | some c => "background-color:" ++ rgbToCssHex c ++ ";"
    | none => ""
  let bgi := match st.bgImage with
    | some img => "background-image:url(\"" ++ img.val ++ "\");background-repeat:no-repeat;background-position:center top;"
    | none => ""
  let fw := if st.bold then "font-weight:bold;" else ""
  let fs := if st.italic then "font-style:italic;" else ""
  let td := if st.underline then "text-decoration:underline;" else ""
  let tt := if st.uppercase then "text-transform:uppercase;" else ""
  let lh := match st.lineHeightPct with
    | some pct => "line-height:" ++ natToDec pct ++ "%;"
    | none => ""
  let ta := match st.textAlign with
    | .left => ""
    | al => "text-align:" ++ serializeHAlign al ++ ";"
  let ws :=
    if st.preformatted then "white-space:pre;"
    else if st.nowrap then "white-space:nowrap;"
    else ""
  let ls := if st.listStyleNone then "list-style-type:none;" else ""
  let ov := if st.overflowAuto then "overflow:auto;" else ""
  let disp :=
    if st.displayNone then "display:none;"
    else if st.blockDisplay then "display:block;"
    else if st.inlineDisplay then "display:inline;"
    else ""
  let head :=
    ".s" ++ natToDec idx ++ "{" ++ ff ++
    "font-size:" ++ natToDec st.fontSizePx.val ++ "px;" ++
    "color:" ++ rgbToCssHex st.textColor ++ ";" ++ bg
  let tail :=
    (fw ++ fs ++ td ++ tt ++ lh ++ ta ++ ws ++ ls ++ ov ++ disp ++
     serializeBoxStyle st.box) ++ "}\n"
  (head ++ bgi) ++ tail

def serializeSheetList (idx : Nat) : List Style2000 → String
  | [] => ""
  | st :: rest => serializeStyleRule idx st ++ serializeSheetList (idx + 1) rest

def baseCssLines : List String :=
  [ "body{margin:0;padding:0;font-family:Arial,Helvetica,Verdana,sans-serif;font-size:13px;line-height:1.35}"
  , "h1,h2,h3,h4,h5,h6,p,ul,ol,li,blockquote,form,pre{margin:0;padding:0}"
  , "button{margin:0;padding:0;border:0;background-color:transparent}"
  , "em,i{font-style:normal}"
  , "table{border-collapse:collapse}"
  , "td{padding:0;vertical-align:top}"
  , "td li{list-style-type:none}"
  , "img{border:0}"
  , "a{color:#039;text-decoration:none}"
  , "a:visited{color:#551A8B}"
  , "pre{font-family:\"Courier New\",Courier,monospace;white-space:pre;overflow:auto}"
  , ".w2k_trig{text-decoration:none;font-weight:bold}"
  , ".w2k_mark{font-family:\"Courier New\",Courier,monospace;font-weight:bold}"
  , ".w2k_tab{text-decoration:none}"
  ]

def serializeTagName : Html401ContainerTag → String
  | .div => "div"
  | .span => "span"
  | .p => "p"
  | .h1 => "h1"
  | .h2 => "h2"
  | .h3 => "h3"
  | .h4 => "h4"
  | .h5 => "h5"
  | .h6 => "h6"
  | .ul => "ul"
  | .ol => "ol"
  | .li => "li"
  | .pre => "pre"
  | .blockquote => "blockquote"
  | .form => "form"
  | .select => "select"
  | .option => "option"
  | .textarea => "textarea"
  | .strong => "strong"
  | .em => "em"
  | .code => "code"

def serializeFormMethod : Html401FormMethod → String
  | .get => "get"
  | .post => "post"

def serializeButtonType : Html401ButtonType → String
  | .submit => "submit"
  | .reset => "reset"
  | .button => "button"

def serializeInputType : Html401InputType → String
  | .text => "text"
  | .password => "password"
  | .checkbox => "checkbox"
  | .radio => "radio"
  | .submit => "submit"
  | .reset => "reset"
  | .hidden => "hidden"
  | .button => "button"

mutual
  def serializeNode {nc nw : Nat} : Html401Node nc nw → String
    | .text val => encodeHtml val
    | .br => "<br>\n"
    | .hr cls => "<hr class=\"s" ++ natToDec cls.val ++ "\">\n"
    | .container tag cls attrs cs =>
      let t := serializeTagName tag
      let idAttr := match attrs.domId with
        | some s => " id=\"" ++ encodeHtml s ++ "\""
        | none => ""
      let nameAttr := match attrs.name with
        | some s => if s.isEmpty then "" else " name=\"" ++ encodeHtml s ++ "\""
        | none => ""
      let valAttr := match attrs.value with
        | some s => " value=\"" ++ encodeHtml s ++ "\""
        | none => ""
      let selAttr := if attrs.selected then " selected" else ""
      "<" ++ t ++ " class=\"s" ++ natToDec cls.val ++ "\"" ++
      idAttr ++ nameAttr ++ valAttr ++ selAttr ++ ">" ++
      serializeNodes cs ++ "</" ++ t ++ ">"
    | .link href _ cls cs =>
      "<a href=\"" ++ encodeHtml href ++ "\" class=\"s" ++ natToDec cls.val ++ "\">" ++
      serializeNodes cs ++ "</a>"
    | .form act _ meth cls cs =>
      "<form action=\"" ++ encodeHtml act ++ "\" method=\"" ++ serializeFormMethod meth ++
      "\" class=\"s" ++ natToDec cls.val ++ "\">\n" ++
      serializeNodes cs ++ "</form>\n"
    | .button ty name cls cs =>
      let nameAttr := if name.isEmpty then "" else " name=\"" ++ encodeHtml name ++ "\""
      "<button type=\"" ++ serializeButtonType ty ++ "\"" ++ nameAttr ++
      " class=\"s" ++ natToDec cls.val ++ "\">" ++
      serializeNodes cs ++ "</button>"
    | .actionButton href _ cls cs =>
      "<a href=\"" ++ encodeHtml href ++ "\" class=\"s" ++ natToDec cls.val ++ "\">" ++
      serializeNodes cs ++ "</a>"
    | .img src _ alt w h cls =>
      let wAttr := match w with | some n => " width=\"" ++ natToDec n ++ "\"" | none => ""
      let hAttr := match h with | some n => " height=\"" ++ natToDec n ++ "\"" | none => ""
      "<img src=\"" ++ encodeHtml src ++ "\" alt=\"" ++ encodeHtml alt ++ "\"" ++
      wAttr ++ hAttr ++ " class=\"s" ++ natToDec cls.val ++ "\">"
    | .input ty name val title chk cls =>
      let nameAttr := if name.isEmpty then "" else " name=\"" ++ encodeHtml name ++ "\""
      let valAttr := if val.isEmpty && ty != .hidden && ty != .submit then "" else " value=\"" ++ encodeHtml val ++ "\""
      let ttlAttr := if title.isEmpty then "" else " title=\"" ++ encodeHtml title ++ "\""
      let chkAttr := if chk && (ty == .checkbox || ty == .radio) then " checked" else ""
      "<input type=\"" ++ serializeInputType ty ++ "\"" ++ nameAttr ++ valAttr ++ ttlAttr ++ chkAttr ++
      " class=\"s" ++ natToDec cls.val ++ "\">"
    | .table cls al cp cs bdr wp wpx rows =>
      let alAttr := serializeTableAlign al
      let bdrAttr := if bdr == 0 then "" else " border=\"" ++ natToDec bdr ++ "\""
      let wAttr := match wp with
        | some pct => " width=\"" ++ natToDec pct ++ "%\""
        | none =>
          match wpx with
          | some px => if px > 0 then " width=\"" ++ natToDec px ++ "\"" else ""
          | none => ""
      "<table class=\"s" ++ natToDec cls.val ++ "\"" ++ alAttr ++
      " cellpadding=\"" ++ natToDec cp ++
      "\" cellspacing=\"" ++ natToDec cs ++ "\"" ++ bdrAttr ++
      wAttr ++ ">\n" ++ serializeRows rows ++ "</table>\n"
    | .disclosureTrigger wid io cls lbl =>
      let idStr := natToDec wid.val
      let marker := if io then "[-]" else "[+]"
      let ioJs := if io then "true" else "false"
      "<div class=\"s" ++ natToDec cls.val ++ "\">" ++
      "<a href=\"#\" class=\"w2k_trig\" onclick=\"return w2kToggle('w2k_p" ++ idStr ++
      "','w2k_m" ++ idStr ++ "'," ++ ioJs ++ ");\">" ++
      "<span id=\"w2k_m" ++ idStr ++ "\" class=\"w2k_mark\">" ++ marker ++ "</span> " ++
      serializeNodes lbl ++ "</a></div>\n"
    | .disclosurePanel wid cls cs =>
      "<div id=\"w2k_p" ++ natToDec wid.val ++ "\" class=\"s" ++ natToDec cls.val ++ "\">" ++
      serializeNodes cs ++ "</div>\n"
    | .tabTrigger wid idx cnt _ cls lbl =>
      let widStr := natToDec wid.val
      let idxStr := natToDec idx
      "<a href=\"#\" id=\"w2k_t" ++ widStr ++ "_t_" ++ idxStr ++
      "\" class=\"s" ++ natToDec cls.val ++ " w2k_tab\" onclick=\"return w2kTab('w2k_t" ++
      widStr ++ "'," ++ natToDec cnt ++ "," ++ idxStr ++ ");\">" ++
      serializeNodes lbl ++ "</a>"
    | .tabPanel wid idx cls cs =>
      "<div id=\"w2k_t" ++ natToDec wid.val ++ "_" ++ natToDec idx ++
      "\" class=\"s" ++ natToDec cls.val ++ "\">" ++
      serializeNodes cs ++ "</div>\n"

  def serializeNodes {nc nw : Nat} : List (Html401Node nc nw) → String
    | [] => ""
    | n :: ns => serializeNode n ++ serializeNodes ns

  def serializeRow {nc nw : Nat} : Html401Row nc nw → String
    | .mk cells => "<tr>" ++ serializeCells cells ++ "</tr>\n"

  def serializeRows {nc nw : Nat} : List (Html401Row nc nw) → String
    | [] => ""
    | r :: rs => serializeRow r ++ serializeRows rs

  def serializeCell {nc nw : Nat} : Html401Cell nc nw → String
    | .mk col cls wp wpct ha va nw body =>
      let haAttr := match ha with
        | some a => " align=\"" ++ serializeHAlign a ++ "\""
        | none => ""
      let vaAttr := match va with
        | .top => ""
        | _ => " valign=\"" ++ serializeVAlign va ++ "\""
      let csAttr := if col.val > 1 then " colspan=\"" ++ natToDec col.val ++ "\"" else ""
      let wAttr := match wpct with
        | some pct => " width=\"" ++ natToDec pct ++ "%\""
        | none =>
          match wp with
          | some w => if w > 0 then " width=\"" ++ natToDec w ++ "\"" else ""
          | none => ""
      let nwAttr := if nw then " nowrap" else ""
      "<td class=\"s" ++ natToDec cls.val ++ "\"" ++ haAttr ++ vaAttr ++
      csAttr ++ wAttr ++ nwAttr ++ ">" ++
      serializeNodes body ++ "</td>"

  def serializeCells {nc nw : Nat} : List (Html401Cell nc nw) → String
    | [] => ""
    | c :: cs => serializeCell c ++ serializeCells cs
end

def serializeBodyCss (m p : Edges) : String :=
  if m.isZero && p.isZero then ""
  else "body{margin:" ++ serializeEdges m ++ ";padding:" ++ serializeEdges p ++ "}\n"

/-- Serialize the complete CSS1 `<style>` block body for a compiled `Html401Doc`. -/
def serializeCss (doc : Html401Doc) : String :=
  joinLines baseCssLines ++ "\n" ++
  serializeBodyCss doc.bodyMargin doc.bodyPadding ++
  serializeSheetList 0 doc.sheet.toList

/-- Serialize a compiled `Html401Doc` into strictly 7-bit US-ASCII HTML 4.01 Transitional. -/
def serialize (doc : Html401Doc) : String :=
  let scriptBlock :=
    if doc.microJS.widgets.isEmpty then ""
    else
      "<script type=\"text/javascript\">\n" ++ emitMicroJS doc.microJS ++ "\n</script>\n"
  "<!DOCTYPE HTML PUBLIC \"-//W3C//DTD HTML 4.01 Transitional//EN\" \"http://www.w3.org/TR/html4/loose.dtd\">\n" ++
  "<html>\n<head>\n" ++
  "<meta http-equiv=\"Content-Type\" content=\"text/html; charset=us-ascii\">\n" ++
  "<meta name=\"generator\" content=\"html2000 (Lean 4 verified compiler)\">\n" ++
  "<title>" ++ encodeHtml doc.title ++ "</title>\n" ++
  "<style type=\"text/css\">\n" ++
  serializeCss doc ++
  "</style>\n" ++
  scriptBlock ++
  "</head>\n" ++
  "<body bgcolor=\"" ++ rgbToHex doc.bodyBg ++ "\">\n" ++
  serializeNodes doc.body ++
  "\n</body>\n</html>\n"

end Html2000
