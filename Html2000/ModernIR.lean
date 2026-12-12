import Html2000.Basic

namespace Html2000

/-- Modern CSS computed style attached to an element node. -/
structure ModernStyle where
  display : Display := .block
  gridCols : Nat := 0
  boxSizing : BoxSizing := .borderBox
  widthPx : Option Nat := none
  heightPx : Option Nat := none
  minHeightPx : Option Nat := none
  padding : Edges := Edges.zero
  margin : Edges := Edges.zero
  border : Edges := Edges.zero
  borderColor : RGBA := ⟨0, 0, 0, 0⟩
  borderColors : Option BorderColorsRGBA := none
  bgColor : RGBA := ⟨0, 0, 0, 0⟩
  bgImage : Option String := none
  textColor : RGBA := ⟨0, 0, 0, 255⟩
  opacity : Nat := 255
  fontSizePx : Nat := 14
  fontWeight : Nat := 400
  fontItalic : Bool := false
  fontFamily : String := "sans-serif"
  textAlign : HAlign := .left
  underline : Bool := false
  uppercase : Bool := false
  lineHeightPct : Option Nat := none
  preformatted : Bool := false
  gapPx : Nat := 0
  justify : JustifyContent := .start
  vAlign : VAlign := .top
  floatSide : Option HAlign := none
  centered : Bool := false
  nowrap : Bool := false
  listStyleNone : Bool := false
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Metadata for a modern HTML element node. -/
structure ElementData where
  tag : String
  href : Option String := none
  src : Option String := none
  alt : Option String := none
  imgWidth : Option Nat := none
  imgHeight : Option Nat := none
  inputType : Option String := none
  inputName : Option String := none
  inputValue : Option String := none
  placeholder : Option String := none
  inputChecked : Bool := false
  formAction : Option String := none
  formMethod : Option String := none
  optionValue : Option String := none
  optionSelected : Bool := false
  buttonType : Option String := none
  colspan : Nat := 1
  isOpen : Bool := false
  role : Option String := none
  style : ModernStyle := {}
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Modern DOM tree (ComputedDOM IR). -/
inductive ModernNode where
  | text (val : String)
  | elem (data : ElementData) (children : List ModernNode)
  deriving Repr, Inhabited

/-- Top-level ComputedDOM document. -/
structure ModernDoc where
  title : String := "Untitled"
  url : String := ""
  viewportWidth : Nat := 1024
  bodyBg : RGBA := ⟨255, 255, 255, 255⟩
  bodyMargin : Edges := Edges.zero
  bodyPadding : Edges := Edges.zero
  body : List ModernNode := []
  deriving Repr, Inhabited

/-! ### Zero-Dependency JSON Parser (avoids linking 80+ MB `libLean.a`) -/

/-- Lightweight JSON AST for ComputedDOM input. -/
inductive JsonVal where
  | null
  | bool (b : Bool)
  | num (neg : Bool) (intPart : Nat) (fracNum : Nat) (fracDigits : Nat) (expNeg : Bool) (expVal : Nat)
  | str (s : String)
  | arr (items : Array JsonVal)
  | obj (fields : Array (String × JsonVal))
  deriving Inhabited

private def isJsonWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

private def hexVal? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private partial def skipJsonWs (s : String) (it : String.Iterator) : String.Iterator :=
  if it.atEnd then it
  else if isJsonWs it.curr then skipJsonWs s it.next
  else it

private def parseHex4 (it : String.Iterator) : Except String (Nat × String.Iterator) := do
  let mut acc : Nat := 0
  let mut cur := it
  for _ in [0, 1, 2, 3] do
    if cur.atEnd then throw "Unexpected end of input in \\uXXXX escape"
    match hexVal? cur.curr with
    | some d =>
      acc := acc * 16 + d
      cur := cur.next
    | none => throw s!"Invalid hex digit '{cur.curr}' in \\uXXXX escape"
  return (acc, cur)

private partial def parseJsonStringAux (it : String.Iterator) (acc : List Char) :
    Except String (String × String.Iterator) := do
  if it.atEnd then throw "Unterminated JSON string"
  let c := it.curr
  let it1 := it.next
  if c == '"' then
    return (String.mk acc.reverse, it1)
  else if c == '\\' then
    if it1.atEnd then throw "Unterminated JSON escape"
    let esc := it1.curr
    let it2 := it1.next
    match esc with
    | '"' => parseJsonStringAux it2 ('"' :: acc)
    | '\\' => parseJsonStringAux it2 ('\\' :: acc)
    | '/' => parseJsonStringAux it2 ('/' :: acc)
    | 'b' => parseJsonStringAux it2 (Char.ofNat 8 :: acc)
    | 'f' => parseJsonStringAux it2 (Char.ofNat 12 :: acc)
    | 'n' => parseJsonStringAux it2 ('\n' :: acc)
    | 'r' => parseJsonStringAux it2 ('\r' :: acc)
    | 't' => parseJsonStringAux it2 ('\t' :: acc)
    | 'u' =>
      let (u1, it3) ← parseHex4 it2
      -- Handle UTF-16 surrogate pairs (\uD800..\uDBFF followed by \uDC00..\uDFFF)
      if 0xD800 ≤ u1 && u1 ≤ 0xDBFF && !it3.atEnd && it3.curr == '\\' then
        let it4 := it3.next
        if !it4.atEnd && it4.curr == 'u' then
          let (u2, it5) ← parseHex4 it4.next
          if 0xDC00 ≤ u2 && u2 ≤ 0xDFFF then
            let cp := 0x10000 + ((u1 - 0xD800) <<< 10) + (u2 - 0xDC00)
            parseJsonStringAux it5 (Char.ofNat cp :: acc)
          else
            parseJsonStringAux it3 (Char.ofNat u1 :: acc)
        else
          parseJsonStringAux it3 (Char.ofNat u1 :: acc)
      else
        parseJsonStringAux it3 (Char.ofNat u1 :: acc)
    | other => throw s!"Invalid JSON escape '\\{other}'"
  else
    parseJsonStringAux it1 (c :: acc)

private partial def parseDigits (it : String.Iterator) (acc count : Nat) :
    Nat × Nat × String.Iterator :=
  if it.atEnd then (acc, count, it)
  else
    let c := it.curr
    if '0' ≤ c ∧ c ≤ '9' then
      let d := c.toNat - '0'.toNat
      if count < 18 then
        parseDigits it.next (acc * 10 + d) (count + 1)
      else
        parseDigits it.next acc count
    else
      (acc, count, it)

private def parseJsonNumber (it : String.Iterator) : Except String (JsonVal × String.Iterator) := do
  let (neg, it1) :=
    if !it.atEnd && it.curr == '-' then (true, it.next) else (false, it)
  let (intPart, intCnt, it2) := parseDigits it1 0 0
  if intCnt == 0 then throw "Expected digit in JSON number"
  let (fracNum, fracDigits, it3) :=
    if !it2.atEnd && it2.curr == '.' then
      parseDigits it2.next 0 0
    else
      (0, 0, it2)
  let (expNeg, expVal, it4) :=
    if !it3.atEnd && (it3.curr == 'e' || it3.curr == 'E') then
      let itE := it3.next
      let (en, itE2) :=
        if !itE.atEnd && itE.curr == '-' then (true, itE.next)
        else if !itE.atEnd && itE.curr == '+' then (false, itE.next)
        else (false, itE)
      let (ev, _, itE3) := parseDigits itE2 0 0
      (en, ev, itE3)
    else
      (false, 0, it3)
  return (.num neg intPart fracNum fracDigits expNeg expVal, it4)

private def expectLit (lit : String) (it : String.Iterator) : Except String String.Iterator := do
  let mut cur := it
  for ch in lit.toList do
    if cur.atEnd || cur.curr != ch then
      throw s!"Expected '{lit}'"
    cur := cur.next
  return cur

mutual
  private partial def parseJsonValue (s : String) (it : String.Iterator) :
      Except String (JsonVal × String.Iterator) := do
    let it := skipJsonWs s it
    if it.atEnd then throw "Unexpected end of JSON input"
    match it.curr with
    | '"' =>
      let (str, it1) ← parseJsonStringAux it.next []
      return (.str str, it1)
    | '[' => parseJsonArray s it.next #[]
    | '{' => parseJsonObject s it.next #[]
    | 't' =>
      let it1 ← expectLit "true" it
      return (.bool true, it1)
    | 'f' =>
      let it1 ← expectLit "false" it
      return (.bool false, it1)
    | 'n' =>
      let it1 ← expectLit "null" it
      return (.null, it1)
    | '-' | '0' | '1' | '2' | '3' | '4' | '5' | '6' | '7' | '8' | '9' =>
      parseJsonNumber it
    | other => throw s!"Unexpected character '{other}' in JSON"

  private partial def parseJsonArray (s : String) (it : String.Iterator) (acc : Array JsonVal) :
      Except String (JsonVal × String.Iterator) := do
    let it := skipJsonWs s it
    if it.atEnd then throw "Unterminated JSON array"
    if it.curr == ']' then return (.arr acc, it.next)
    let (v, it1) ← parseJsonValue s it
    let acc1 := acc.push v
    let it2 := skipJsonWs s it1
    if it2.atEnd then throw "Unterminated JSON array"
    if it2.curr == ',' then
      parseJsonArray s it2.next acc1
    else if it2.curr == ']' then
      return (.arr acc1, it2.next)
    else
      throw s!"Expected ',' or ']' in JSON array, got '{it2.curr}'"

  private partial def parseJsonObject (s : String) (it : String.Iterator)
      (acc : Array (String × JsonVal)) : Except String (JsonVal × String.Iterator) := do
    let it := skipJsonWs s it
    if it.atEnd then throw "Unterminated JSON object"
    if it.curr == '}' then return (.obj acc, it.next)
    if it.curr != '"' then throw s!"Expected string key in JSON object, got '{it.curr}'"
    let (key, it1) ← parseJsonStringAux it.next []
    let it2 := skipJsonWs s it1
    if it2.atEnd || it2.curr != ':' then throw "Expected ':' after JSON object key"
    let (val, it3) ← parseJsonValue s it2.next
    let acc1 := acc.push (key, val)
    let it4 := skipJsonWs s it3
    if it4.atEnd then throw "Unterminated JSON object"
    if it4.curr == ',' then
      parseJsonObject s it4.next acc1
    else if it4.curr == '}' then
      return (.obj acc1, it4.next)
    else
      throw s!"Expected ',' or '}' in JSON object, got '{it4.curr}'"
end

def parseJson (s : String) : Except String JsonVal := do
  let (v, _) ← parseJsonValue s s.mkIterator
  return v

/-! ### Tolerant JSON Parsing -/

private def jsonNumToNat (neg : Bool) (intPart fracNum fracDigits : Nat)
    (expNeg : Bool) (expVal : Nat) : Nat :=
  if neg then 0
  else if !expNeg && expVal == 0 then
    if fracDigits == 0 then intPart
    else
      let denom := 10 ^ fracDigits
      intPart + (if fracNum * 2 ≥ denom then 1 else 0)
  else if expNeg then
    if expVal > 18 then 0
    else
      let denom := 10 ^ expVal
      (intPart + denom / 2) / denom
  else
    if expVal > 9 then intPart
    else
      let scale := 10 ^ expVal
      let fracScaled :=
        if fracDigits == 0 then 0
        else if expVal ≥ fracDigits then fracNum * (10 ^ (expVal - fracDigits))
        else
          let denom := 10 ^ (fracDigits - expVal)
          (fracNum + denom / 2) / denom
      intPart * scale + fracScaled

private def jsonToNatOpt : JsonVal → Option Nat
  | .num neg ip fn fd en ev => some (jsonNumToNat neg ip fn fd en ev)
  | .str s => s.trim.toNat?
  | _ => none

private def getField (j : JsonVal) (k : String) : Option JsonVal :=
  match j with
  | .obj fields =>
    match fields.find? (fun p => p.1 == k) with
    | some (_, .null) => none
    | some (_, v) => some v
    | none => none
  | _ => none

private def getNatD (j : JsonVal) (k : String) (d : Nat) : Nat :=
  match getField j k with
  | some v => (jsonToNatOpt v).getD d
  | none => d

private def getOptNat (j : JsonVal) (k : String) : Option Nat :=
  match getField j k with
  | some v => jsonToNatOpt v
  | none => none

private def getStrD (j : JsonVal) (k : String) (d : String) : String :=
  match getField j k with
  | some (.str s) => s
  | _ => d

private def getOptStr (j : JsonVal) (k : String) : Option String :=
  match getField j k with
  | some (.str s) => some s
  | _ => none

private def getBoolD (j : JsonVal) (k : String) (d : Bool) : Bool :=
  match getField j k with
  | some (.bool b) => b
  | _ => d

private def parseRGBA (j : JsonVal) (default : RGBA) : RGBA :=
  match j with
  | .obj _ =>
    { r := getNatD j "r" default.r
    , g := getNatD j "g" default.g
    , b := getNatD j "b" default.b
    , a := getNatD j "a" default.a }
  | _ => default

private def getRGBAD (j : JsonVal) (k : String) (d : RGBA) : RGBA :=
  match getField j k with
  | some v => parseRGBA v d
  | none => d

private def parseEdges (j : JsonVal) : Edges :=
  match j with
  | .obj _ =>
    { top := getNatD j "top" 0
    , right := getNatD j "right" 0
    , bottom := getNatD j "bottom" 0
    , left := getNatD j "left" 0 }
  | _ => Edges.zero

private def getEdgesD (j : JsonVal) (k : String) : Edges :=
  match getField j k with
  | some v => parseEdges v
  | none => Edges.zero

private def parseDisplay (s : String) : Display :=
  match s with
  | "block" => .block
  | "inline" => .inline
  | "inlineBlock" => .inlineBlock
  | "inline-block" => .inlineBlock
  | "flexRow" => .flexRow
  | "flex" => .flexRow
  | "flexCol" => .flexCol
  | "grid" => .grid
  | "table" => .table
  | "tableRow" => .tableRow
  | "table-row" => .tableRow
  | "tableCell" => .tableCell
  | "table-cell" => .tableCell
  | "listItem" => .listItem
  | "list-item" => .listItem
  | "none" => .none
  | _ => .block

private def parseBoxSizing (s : String) : BoxSizing :=
  match s with
  | "contentBox" => .contentBox
  | "content-box" => .contentBox
  | _ => .borderBox

private def parseHAlign (s : String) : HAlign :=
  match s with
  | "center" => .center
  | "right" => .right
  | _ => .left

private def parseJustifyContent (s : String) : JustifyContent :=
  match s with
  | "center" => .center
  | "end" | "flex-end" => .end
  | "spaceBetween" | "space-between" => .spaceBetween
  | _ => .start

private def parseVAlign (s : String) : VAlign :=
  match s with
  | "middle" | "center" => .middle
  | "bottom" | "flex-end" => .bottom
  | _ => .top

private def parseFloatSide (sOpt : Option String) : Option HAlign :=
  match sOpt with
  | some "left" => some .left
  | some "right" => some .right
  | _ => none

private def parseBorderColorsRGBA (j : JsonVal) (fallback : RGBA) : Option BorderColorsRGBA :=
  match j with
  | .obj _ =>
    some
      { top := getRGBAD j "top" fallback
      , right := getRGBAD j "right" fallback
      , bottom := getRGBAD j "bottom" fallback
      , left := getRGBAD j "left" fallback }
  | _ => none

private def parseModernStyle (j : JsonVal) : ModernStyle :=
  match j with
  | .obj _ =>
    let bc := getRGBAD j "borderColor" ⟨0, 0, 0, 0⟩
    { display := parseDisplay (getStrD j "display" "block")
    , gridCols := getNatD j "gridCols" 0
    , boxSizing := parseBoxSizing (getStrD j "boxSizing" "borderBox")
    , widthPx := getOptNat j "widthPx"
    , heightPx := getOptNat j "heightPx"
    , minHeightPx := getOptNat j "minHeightPx"
    , padding := getEdgesD j "padding"
    , margin := getEdgesD j "margin"
    , border := getEdgesD j "border"
    , borderColor := bc
    , borderColors := match getField j "borderColors" with
        | some v => parseBorderColorsRGBA v bc
        | none => none
    , bgColor := getRGBAD j "bgColor" ⟨0, 0, 0, 0⟩
    , bgImage := getOptStr j "bgImage"
    , textColor := getRGBAD j "textColor" ⟨0, 0, 0, 255⟩
    , opacity := getNatD j "opacity" 255
    , fontSizePx := getNatD j "fontSizePx" 14
    , fontWeight := getNatD j "fontWeight" 400
    , fontItalic := getBoolD j "fontItalic" false
    , fontFamily := getStrD j "fontFamily" "sans-serif"
    , textAlign := parseHAlign (getStrD j "textAlign" "left")
    , underline := getBoolD j "underline" false
    , uppercase := getBoolD j "uppercase" false
    , lineHeightPct := getOptNat j "lineHeightPct"
    , preformatted := getBoolD j "preformatted" false
    , gapPx := getNatD j "gapPx" 0
    , justify := parseJustifyContent (getStrD j "justify" "start")
    , vAlign := parseVAlign (getStrD j "vAlign" "top")
    , floatSide := parseFloatSide (getOptStr j "floatSide")
    , centered := getBoolD j "centered" false
    , nowrap := getBoolD j "nowrap" false
    , listStyleNone := getBoolD j "listStyleNone" false }
  | _ => {}

partial def parseModernNode (j : JsonVal) : Except String ModernNode := do
  let kind := getStrD j "kind" ""
  match kind with
  | "text" =>
    return .text (getStrD j "value" "")
  | "element" =>
    let style := match getField j "style" with
      | some sj => parseModernStyle sj
      | none => {}
    let data : ElementData :=
      { tag := getStrD j "tag" "div"
      , href := getOptStr j "href"
      , src := getOptStr j "src"
      , alt := getOptStr j "alt"
      , imgWidth := getOptNat j "imgWidth"
      , imgHeight := getOptNat j "imgHeight"
      , inputType := getOptStr j "inputType"
      , inputName := getOptStr j "inputName"
      , inputValue := getOptStr j "inputValue"
      , placeholder := getOptStr j "placeholder"
      , inputChecked := getBoolD j "inputChecked" false
      , formAction := getOptStr j "formAction"
      , formMethod := getOptStr j "formMethod"
      , optionValue := getOptStr j "optionValue"
      , optionSelected := getBoolD j "optionSelected" false
      , buttonType := getOptStr j "buttonType"
      , colspan := max 1 (getNatD j "colspan" 1)
      , isOpen := getBoolD j "isOpen" false
      , role := getOptStr j "role"
      , style := style }
    let children ← match getField j "children" with
      | some (.arr arr) =>
        let mut acc : List ModernNode := []
        for c in arr.toList do
          let cn ← parseModernNode c
          acc := cn :: acc
        pure acc.reverse
      | _ => pure []
    return .elem data children
  | other =>
    throw s!"Unknown ModernNode kind: '{other}'"

def parseModernDoc (j : JsonVal) : Except String ModernDoc := do
  let title := getStrD j "title" "Untitled"
  let url := getStrD j "url" ""
  let viewportWidth := getNatD j "viewportWidth" 1024
  let bodyBg := getRGBAD j "bodyBg" ⟨255, 255, 255, 255⟩
  let bodyMargin := getEdgesD j "bodyMargin"
  let bodyPadding := getEdgesD j "bodyPadding"
  let body ← match getField j "body" with
    | some (.arr arr) =>
      let mut acc : List ModernNode := []
      for c in arr.toList do
        let cn ← parseModernNode c
        acc := cn :: acc
      pure acc.reverse
    | _ => pure []
  return { title, url, viewportWidth, bodyBg, bodyMargin, bodyPadding, body }

def parseModernDocJson (raw : String) : Except String ModernDoc := do
  let j ← parseJson raw
  parseModernDoc j

/-! ### Dropped Elements & Observable Extractors -/

/-- Elements dropped during compilation: `display: none` or non-visual / unsafe tags. -/
def isDroppedElement (d : ElementData) : Bool :=
  d.style.display == .none ||
  ["script", "style", "noscript", "template", "head", "meta", "link", "svg"].contains
    (toLowerAscii d.tag)

def isDroppedNode : ModernNode → Bool
  | .text _ => false
  | .elem d _ => isDroppedElement d

mutual
  /-- All visible text strings in document order. -/
  def ModernNode.visibleTexts : ModernNode → List String
    | .text val => [val]
    | .elem d children =>
      if isDroppedElement d then []
      else ModernNode.visibleTextsList children

  def ModernNode.visibleTextsList : List ModernNode → List String
    | [] => []
    | n :: ns => n.visibleTexts ++ ModernNode.visibleTextsList ns
end

def ModernDoc.visibleTexts (doc : ModernDoc) : List String :=
  ModernNode.visibleTextsList doc.body

theorem ModernNode.visibleTextsList_append (xs ys : List ModernNode) :
    ModernNode.visibleTextsList (xs ++ ys) =
      ModernNode.visibleTextsList xs ++ ModernNode.visibleTextsList ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [ModernNode.visibleTextsList, ih, List.append_assoc]

/-- Extract the sanitized link URL if this element is a non-dropped `<a>` with a safe `href`. -/
def elemSafeLink (d : ElementData) : List String :=
  if toLowerAscii d.tag == "a" then
    match d.href with
    | some h =>
      match sanitizeUrl h with
      | some u => [u]
      | none => []
    | none => []
  else []

mutual
  /-- All sanitized `<a href>` links in document order. -/
  def ModernNode.safeLinks : ModernNode → List String
    | .text _ => []
    | .elem d children =>
      if isDroppedElement d then []
      else elemSafeLink d ++ ModernNode.safeLinksList children

  def ModernNode.safeLinksList : List ModernNode → List String
    | [] => []
    | n :: ns => n.safeLinks ++ ModernNode.safeLinksList ns
end

def ModernDoc.safeLinks (doc : ModernDoc) : List String :=
  ModernNode.safeLinksList doc.body

theorem ModernNode.safeLinksList_append (xs ys : List ModernNode) :
    ModernNode.safeLinksList (xs ++ ys) =
      ModernNode.safeLinksList xs ++ ModernNode.safeLinksList ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [ModernNode.safeLinksList, ih, List.append_assoc]

mutual
  /-- Total number of nodes in a `ModernNode` subtree (for CLI diagnostics). -/
  def ModernNode.nodeCount : ModernNode → Nat
    | .text _ => 1
    | .elem _ cs => 1 + ModernNode.nodeCountList cs

  def ModernNode.nodeCountList : List ModernNode → Nat
    | [] => 0
    | n :: ns => n.nodeCount + ModernNode.nodeCountList ns
end

def ModernDoc.nodeCount (doc : ModernDoc) : Nat :=
  ModernNode.nodeCountList doc.body

end Html2000
