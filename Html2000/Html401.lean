import Html2000.Basic
import Html2000.MicroJS

namespace Html2000

/-! ### Box-Model Independence Invariant (IE5 Quirks vs W3C CSS1/CSS2) -/

/--
A CSS1 box style that is **intrinsically box-model independent**:
- `.sized` may specify an explicit `width`/`height`, but has **zero** padding and border.
- `.framed` may specify `padding` and `border`, but leaves `width` as `auto`.

Because the combination `(explicit width) + (non-zero padding or border)` is
unrepresentable, W3C CSS1 and IE 5.0 Quirks Mode compute identical outer and
content widths for every `BoxStyle`.
-/
inductive BoxStyle where
  | sized (widthPx : Option Nat) (heightPx : Option Nat) (margin : Edges)
  | framed (padding : Edges) (border : Edges) (borderColors : BorderColors) (margin : Edges)
  deriving DecidableEq, Repr, BEq

namespace BoxStyle

def default : BoxStyle := .sized none none Edges.zero

instance : Inhabited BoxStyle := ⟨default⟩

/-- W3C CSS1/CSS2 outer (border-box) width inside available container width `avail`. -/
def outerWidthW3C (b : BoxStyle) (avail : Nat) : Nat :=
  match b with
  | .sized (some w) _ _ => w + 0 + 0
  | .sized none _ m => avail - m.horiz
  | .framed _ _ _ m => avail - m.horiz

/-- IE 5.0/5.5 Quirks Mode outer (border-box) width inside available container width `avail`. -/
def outerWidthIE5 (b : BoxStyle) (avail : Nat) : Nat :=
  match b with
  | .sized (some w) _ _ => w
  | .sized none _ m => avail - m.horiz
  | .framed _ _ _ m => avail - m.horiz

/-- W3C CSS1/CSS2 inner (content-box) width inside available container width `avail`. -/
def contentWidthW3C (b : BoxStyle) (avail : Nat) : Nat :=
  match b with
  | .sized (some w) _ _ => w
  | .sized none _ m => avail - m.horiz
  | .framed p bd _ m => avail - m.horiz - p.horiz - bd.horiz

/-- IE 5.0/5.5 Quirks Mode inner (content-box) width inside available container width `avail`. -/
def contentWidthIE5 (b : BoxStyle) (avail : Nat) : Nat :=
  match b with
  | .sized (some w) _ _ => w - 0 - 0
  | .sized none _ m => avail - m.horiz
  | .framed p bd _ m => avail - m.horiz - p.horiz - bd.horiz

/-- Modern CSS outer (border-box) width for an explicitly sized box. -/
def modernOuterWidth (sizing : BoxSizing) (w : Nat) (pad bdr : Edges) : Nat :=
  match sizing with
  | .borderBox => w
  | .contentBox => w + pad.horiz + bdr.horiz

/-- Modern CSS inner (content-box) width for an explicitly sized box. -/
def modernContentWidth (sizing : BoxSizing) (w : Nat) (pad bdr : Edges) : Nat :=
  match sizing with
  | .borderBox => w - pad.horiz - bdr.horiz
  | .contentBox => w

/--
Split an explicitly-sized modern box with padding/border into an outer `.sized`
wrapper and an inner `.framed` box whose nested geometry matches modern CSS
identically in both W3C and IE 5.0 engines.
-/
def splitModernBox (sizing : BoxSizing) (w : Nat) (h : Option Nat)
    (pad bdr : Edges) (bdrColors : BorderColors) (mrg : Edges) : BoxStyle × BoxStyle :=
  let targetOuter := modernOuterWidth sizing w pad bdr
  (.sized (some targetOuter) h mrg, .framed pad bdr bdrColors Edges.zero)

/-- Predicate stating any explicit `.sized` pixel width is bounded by `maxW`. -/
def widthBounded (maxW : Nat) : BoxStyle → Prop
  | .sized (some w) _ _ => w ≤ maxW
  | .sized none _ _ => True
  | .framed _ _ _ _ => True

/-- Clamp any explicit `.sized` pixel width to `maxW`, preserving `.framed` boxes identically. -/
def clampWidth (maxW : Nat) : BoxStyle → BoxStyle
  | .sized (some w) h m => .sized (some (min w maxW)) h m
  | other => other

theorem clampWidth_bounded (maxW : Nat) (b : BoxStyle) :
    (b.clampWidth maxW).widthBounded maxW := by
  cases b with
  | sized w h m =>
    cases w with
    | none => trivial
    | some px => exact Nat.min_le_right px maxW
  | framed _ _ _ _ => trivial

end BoxStyle

/-! ### IE 5.0 vs W3C Centering Equivalence Model -/

/--
W3C CSS1 / HTML 4.01 horizontal offset for `<table align="center">` of width `w`
inside available container width `avail`.
(Note: CSS `margin: 0 auto` was ignored in IE5 Quirks Mode giving offset `0`,
whereas HTML 4.01 `<table align="center">` centers identically in both!)
-/
def centerOffsetW3C (alignCenter : Bool) (w avail : Nat) : Nat :=
  if alignCenter then (avail - w) / 2 else 0

/--
IE 5.0/5.5 Quirks Mode horizontal offset for `<table align="center">` of width `w`
inside available container width `avail`.
-/
def centerOffsetIE5 (alignCenter : Bool) (w avail : Nat) : Nat :=
  if alignCenter then (avail - w) / 2 else 0

/-! ### Safe CSS1 Style & Flat Stylesheet -/

/-- Proof-carrying safe CSS1 `url("...")` value (strictly 7-bit ASCII, no breakout chars, no `javascript:`). -/
abbrev SafeCssUrl := { u : String // sanitizeCssUrl u = some u }

/-- A single safe CSS1 rule body (no modern properties, no box-model ambiguity). -/
structure Style2000 where
  box : BoxStyle
  bgColor : Option RGB
  bgImage : Option SafeCssUrl := none
  textColor : RGB
  fontFamily : FontFamily2000
  fontSizePx : { n : Nat // 8 ≤ n ∧ n ≤ 120 }
  bold : Bool
  italic : Bool
  underline : Bool
  uppercase : Bool := false
  lineHeightPct : Option Nat := none
  textAlign : HAlign
  preformatted : Bool
  displayNone : Bool
  nowrap : Bool := false
  listStyleNone : Bool := false
  overflowAuto : Bool := false
  inlineDisplay : Bool := false
  blockDisplay : Bool := false
  deriving DecidableEq

namespace Style2000

def default : Style2000 :=
  { box := BoxStyle.default
  , bgColor := none
  , textColor := ⟨0, 0, 0⟩
  , fontFamily := .verdana
  , fontSizePx := clampFontSize 14
  , bold := false
  , italic := false
  , underline := false
  , textAlign := .left
  , preformatted := false
  , displayNone := false
  , nowrap := false
  , listStyleNone := false
  , overflowAuto := false
  , inlineDisplay := false }

instance : Inhabited Style2000 := ⟨default⟩

end Style2000

abbrev Stylesheet := Array Style2000

/-! ### Intrinsically Typed HTML 4.01 Transitional AST -/

/-- HTML 4.01 `<table align="...">` values for cross-browser floats and centering. -/
inductive TableAlign where
  | none
  | left
  | center
  | right
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Only HTML 4.01 valid `<form method="...">` values. -/
inductive Html401FormMethod where
  | get
  | post
  deriving DecidableEq, Repr, BEq

/-- Only HTML 4.01 valid `<button type="...">` values. -/
inductive Html401ButtonType where
  | submit
  | reset
  | button
  deriving DecidableEq, Repr, BEq

/-- Optional HTML 4.01 attributes on container elements (`id`, `name`, `value`, `selected`). -/
structure ContainerAttrs where
  domId : Option String := none
  name : Option String := none
  value : Option String := none
  selected : Bool := false
  deriving DecidableEq, Repr, BEq

namespace ContainerAttrs
def empty : ContainerAttrs := {}
end ContainerAttrs

/-- Only HTML 4.01 valid `<input type="...">` values. -/
inductive Html401InputType where
  | text
  | password
  | checkbox
  | radio
  | submit
  | reset
  | hidden
  | button
  deriving DecidableEq, Repr, BEq

/-- Only HTML 4.01 Transitional valid container element tags (no HTML5 tags). -/
inductive Html401ContainerTag where
  | div
  | span
  | p
  | h1
  | h2
  | h3
  | h4
  | h5
  | h6
  | ul
  | ol
  | li
  | pre
  | blockquote
  | form
  | select
  | option
  | textarea
  | strong
  | em
  | code
  deriving DecidableEq, Repr, BEq

mutual
  /--
  Polymorphic HTML 4.01 AST parameterized by class reference type `C` and
  Micro-JS widget reference type `W`:
  - Phase 1 (`PreHtml401Node`): `C = Style2000`, `W = WidgetSpec`
  - Phase 2 (`Html401Node nc nw`): `C = Fin nc`, `W = Fin nw`
  -/
  inductive Html401NodeF (C W : Type) where
    | text (val : String)
    | br
    | hr (cls : C)
    | container (tag : Html401ContainerTag) (cls : C) (attrs : ContainerAttrs)
        (children : List (Html401NodeF C W))
    | link (href : String) (hSafe : sanitizeUrl href = some href) (cls : C)
        (children : List (Html401NodeF C W))
    | form (action : String) (hSafe : sanitizeUrl action = some action)
        (method : Html401FormMethod) (cls : C)
        (children : List (Html401NodeF C W))
    | button (ty : Html401ButtonType) (name : String) (cls : C)
        (children : List (Html401NodeF C W))
    | actionButton (href : String) (hSafe : sanitizeUrl href = some href) (cls : C)
        (children : List (Html401NodeF C W))
    | img (src : String) (hSafe : sanitizeUrl src = some src) (alt : String)
        (w h : Option Nat) (cls : C)
    | input (ty : Html401InputType) (name value title : String) (checked : Bool) (cls : C)
    | table (cls : C) (align : TableAlign) (cellpadding cellspacing border : Nat)
        (widthPct : Option Nat) (widthPx : Option Nat) (rows : List (Html401RowF C W))
    | disclosureTrigger (widgetId : W) (initialOpen : Bool)
        (cls : C) (label : List (Html401NodeF C W))
    | disclosurePanel (widgetId : W) (cls : C)
        (children : List (Html401NodeF C W))
    | tabTrigger (widgetId : W) (tabIndex : Nat) (tabCount : Nat) (isActive : Bool)
        (cls : C) (label : List (Html401NodeF C W))
    | tabPanel (widgetId : W) (tabIndex : Nat) (cls : C)
        (children : List (Html401NodeF C W))

  inductive Html401RowF (C W : Type) where
    | mk (cells : List (Html401CellF C W))

  inductive Html401CellF (C W : Type) where
    | mk (colspan : { n : Nat // n ≥ 1 }) (cls : C)
        (widthPx : Option Nat) (widthPct : Option Nat)
        (halign : Option HAlign) (valign : VAlign) (nowrap : Bool)
        (body : List (Html401NodeF C W))
end

abbrev PreHtml401Node := Html401NodeF Style2000 WidgetSpec
abbrev PreHtml401Row := Html401RowF Style2000 WidgetSpec
abbrev PreHtml401Cell := Html401CellF Style2000 WidgetSpec

abbrev Html401Node (numClasses numWidgets : Nat) := Html401NodeF (Fin numClasses) (Fin numWidgets)
abbrev Html401Row (numClasses numWidgets : Nat) := Html401RowF (Fin numClasses) (Fin numWidgets)
abbrev Html401Cell (numClasses numWidgets : Nat) := Html401CellF (Fin numClasses) (Fin numWidgets)

/-- Phase 1 intermediate document prior to stylesheet & widget interning. -/
structure PreHtml401Doc where
  title : String
  bodyBg : RGB
  bodyMargin : Edges := Edges.zero
  bodyPadding : Edges := Edges.zero
  body : List PreHtml401Node

/-- Final intrinsically typed HTML 4.01 Transitional document with verified class & widget bounds. -/
structure Html401Doc where
  title : String
  bodyBg : RGB
  bodyMargin : Edges := Edges.zero
  bodyPadding : Edges := Edges.zero
  sheet : Stylesheet
  microJS : MicroProgram
  body : List (Html401Node sheet.size microJS.widgets.size)

/-! ### Observable Extractors (Visible Texts, Links, Used Classes & Widgets) -/

mutual
  def Html401NodeF.visibleTexts {C W : Type} : Html401NodeF C W → List String
    | .text val => [val]
    | .br => []
    | .hr _ => []
    | .container _ _ _ cs => Html401NodeF.visibleTextsList cs
    | .link _ _ _ cs => Html401NodeF.visibleTextsList cs
    | .form _ _ _ _ cs => Html401NodeF.visibleTextsList cs
    | .button _ _ _ cs => Html401NodeF.visibleTextsList cs
    | .actionButton _ _ _ cs => Html401NodeF.visibleTextsList cs
    | .img _ _ _ _ _ _ => []
    | .input _ _ _ _ _ _ => []
    | .table _ _ _ _ _ _ _ rows => Html401RowF.visibleTextsList rows
    | .disclosureTrigger _ _ _ lbl => Html401NodeF.visibleTextsList lbl
    | .disclosurePanel _ _ cs => Html401NodeF.visibleTextsList cs
    | .tabTrigger _ _ _ _ _ lbl => Html401NodeF.visibleTextsList lbl
    | .tabPanel _ _ _ cs => Html401NodeF.visibleTextsList cs

  def Html401NodeF.visibleTextsList {C W : Type} : List (Html401NodeF C W) → List String
    | [] => []
    | n :: ns => n.visibleTexts ++ Html401NodeF.visibleTextsList ns

  def Html401RowF.visibleTexts {C W : Type} : Html401RowF C W → List String
    | .mk cells => Html401CellF.visibleTextsList cells

  def Html401RowF.visibleTextsList {C W : Type} : List (Html401RowF C W) → List String
    | [] => []
    | r :: rs => r.visibleTexts ++ Html401RowF.visibleTextsList rs

  def Html401CellF.visibleTexts {C W : Type} : Html401CellF C W → List String
    | .mk _ _ _ _ _ _ _ body => Html401NodeF.visibleTextsList body

  def Html401CellF.visibleTextsList {C W : Type} : List (Html401CellF C W) → List String
    | [] => []
    | c :: cs => c.visibleTexts ++ Html401CellF.visibleTextsList cs
end

def PreHtml401Doc.visibleTexts (doc : PreHtml401Doc) : List String :=
  Html401NodeF.visibleTextsList doc.body

def Html401Doc.visibleTexts (doc : Html401Doc) : List String :=
  Html401NodeF.visibleTextsList doc.body

theorem Html401NodeF.visibleTextsList_append {C W : Type} (xs ys : List (Html401NodeF C W)) :
    Html401NodeF.visibleTextsList (xs ++ ys) =
      Html401NodeF.visibleTextsList xs ++ Html401NodeF.visibleTextsList ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Html401NodeF.visibleTextsList, ih, List.append_assoc]

theorem Html401RowF.visibleTextsList_append {C W : Type} (xs ys : List (Html401RowF C W)) :
    Html401RowF.visibleTextsList (xs ++ ys) =
      Html401RowF.visibleTextsList xs ++ Html401RowF.visibleTextsList ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Html401RowF.visibleTextsList, ih, List.append_assoc]

theorem Html401CellF.visibleTextsList_append {C W : Type} (xs ys : List (Html401CellF C W)) :
    Html401CellF.visibleTextsList (xs ++ ys) =
      Html401CellF.visibleTextsList xs ++ Html401CellF.visibleTextsList ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Html401CellF.visibleTextsList, ih, List.append_assoc]

mutual
  def Html401NodeF.links {C W : Type} : Html401NodeF C W → List String
    | .text _ => []
    | .br => []
    | .hr _ => []
    | .container _ _ _ cs => Html401NodeF.linksList cs
    | .link href _ _ cs => href :: Html401NodeF.linksList cs
    | .form _ _ _ _ cs => Html401NodeF.linksList cs
    | .button _ _ _ cs => Html401NodeF.linksList cs
    | .actionButton _ _ _ cs => Html401NodeF.linksList cs
    | .img _ _ _ _ _ _ => []
    | .input _ _ _ _ _ _ => []
    | .table _ _ _ _ _ _ _ rows => Html401RowF.linksList rows
    | .disclosureTrigger _ _ _ lbl => Html401NodeF.linksList lbl
    | .disclosurePanel _ _ cs => Html401NodeF.linksList cs
    | .tabTrigger _ _ _ _ _ lbl => Html401NodeF.linksList lbl
    | .tabPanel _ _ _ cs => Html401NodeF.linksList cs

  def Html401NodeF.linksList {C W : Type} : List (Html401NodeF C W) → List String
    | [] => []
    | n :: ns => n.links ++ Html401NodeF.linksList ns

  def Html401RowF.links {C W : Type} : Html401RowF C W → List String
    | .mk cells => Html401CellF.linksList cells

  def Html401RowF.linksList {C W : Type} : List (Html401RowF C W) → List String
    | [] => []
    | r :: rs => r.links ++ Html401RowF.linksList rs

  def Html401CellF.links {C W : Type} : Html401CellF C W → List String
    | .mk _ _ _ _ _ _ _ body => Html401NodeF.linksList body

  def Html401CellF.linksList {C W : Type} : List (Html401CellF C W) → List String
    | [] => []
    | c :: cs => c.links ++ Html401CellF.linksList cs
end

def PreHtml401Doc.links (doc : PreHtml401Doc) : List String :=
  Html401NodeF.linksList doc.body

def Html401Doc.links (doc : Html401Doc) : List String :=
  Html401NodeF.linksList doc.body

theorem Html401NodeF.linksList_append {C W : Type} (xs ys : List (Html401NodeF C W)) :
    Html401NodeF.linksList (xs ++ ys) =
      Html401NodeF.linksList xs ++ Html401NodeF.linksList ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Html401NodeF.linksList, ih, List.append_assoc]

theorem Html401RowF.linksList_append {C W : Type} (xs ys : List (Html401RowF C W)) :
    Html401RowF.linksList (xs ++ ys) =
      Html401RowF.linksList xs ++ Html401RowF.linksList ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Html401RowF.linksList, ih, List.append_assoc]

theorem Html401CellF.linksList_append {C W : Type} (xs ys : List (Html401CellF C W)) :
    Html401CellF.linksList (xs ++ ys) =
      Html401CellF.linksList xs ++ Html401CellF.linksList ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Html401CellF.linksList, ih, List.append_assoc]

/-! ### Intrinsic Link Safety (every `Html401NodeF` link carries its proof) -/

mutual
  theorem Html401NodeF.links_safe {C W : Type} :
      ∀ (n : Html401NodeF C W) (u : String), u ∈ n.links → sanitizeUrl u = some u
    | .text _, _, h => nomatch h
    | .br, _, h => nomatch h
    | .hr _, _, h => nomatch h
    | .container _ _ _ cs, u, h => Html401NodeF.linksList_safe cs u h
    | .link href hSafe _ cs, u, h => by
      simp only [Html401NodeF.links, List.mem_cons] at h
      cases h with
      | inl heq => subst heq; exact hSafe
      | inr htail => exact Html401NodeF.linksList_safe cs u htail
    | .form _ _ _ _ cs, u, h => Html401NodeF.linksList_safe cs u h
    | .button _ _ _ cs, u, h => Html401NodeF.linksList_safe cs u h
    | .actionButton _ _ _ cs, u, h => Html401NodeF.linksList_safe cs u h
    | .img _ _ _ _ _ _, _, h => nomatch h
    | .input _ _ _ _ _ _, _, h => nomatch h
    | .table _ _ _ _ _ _ _ rows, u, h => Html401RowF.linksList_safe rows u h
    | .disclosureTrigger _ _ _ lbl, u, h => Html401NodeF.linksList_safe lbl u h
    | .disclosurePanel _ _ cs, u, h => Html401NodeF.linksList_safe cs u h
    | .tabTrigger _ _ _ _ _ lbl, u, h => Html401NodeF.linksList_safe lbl u h
    | .tabPanel _ _ _ cs, u, h => Html401NodeF.linksList_safe cs u h

  theorem Html401NodeF.linksList_safe {C W : Type} :
      ∀ (ns : List (Html401NodeF C W)) (u : String),
        u ∈ Html401NodeF.linksList ns → sanitizeUrl u = some u
    | [], _, h => nomatch h
    | n :: ns, u, h => by
      simp only [Html401NodeF.linksList, List.mem_append] at h
      cases h with
      | inl h1 => exact Html401NodeF.links_safe n u h1
      | inr h2 => exact Html401NodeF.linksList_safe ns u h2

  theorem Html401RowF.links_safe {C W : Type} :
      ∀ (r : Html401RowF C W) (u : String), u ∈ r.links → sanitizeUrl u = some u
    | .mk cells, u, h => Html401CellF.linksList_safe cells u h

  theorem Html401RowF.linksList_safe {C W : Type} :
      ∀ (rs : List (Html401RowF C W)) (u : String),
        u ∈ Html401RowF.linksList rs → sanitizeUrl u = some u
    | [], _, h => nomatch h
    | r :: rs, u, h => by
      simp only [Html401RowF.linksList, List.mem_append] at h
      cases h with
      | inl h1 => exact Html401RowF.links_safe r u h1
      | inr h2 => exact Html401RowF.linksList_safe rs u h2

  theorem Html401CellF.links_safe {C W : Type} :
      ∀ (c : Html401CellF C W) (u : String), u ∈ c.links → sanitizeUrl u = some u
    | .mk _ _ _ _ _ _ _ body, u, h => Html401NodeF.linksList_safe body u h

  theorem Html401CellF.linksList_safe {C W : Type} :
      ∀ (cs : List (Html401CellF C W)) (u : String),
        u ∈ Html401CellF.linksList cs → sanitizeUrl u = some u
    | [], _, h => nomatch h
    | c :: cs, u, h => by
      simp only [Html401CellF.linksList, List.mem_append] at h
      cases h with
      | inl h1 => exact Html401CellF.links_safe c u h1
      | inr h2 => exact Html401CellF.linksList_safe cs u h2
end

/-! ### Collecting Used Classes & Widgets, and Proof-Carrying Resolution -/

mutual
  def Html401NodeF.usedClasses {C W : Type} : Html401NodeF C W → List C
    | .text _ => []
    | .br => []
    | .hr cls => [cls]
    | .container _ cls _ cs => cls :: Html401NodeF.usedClassesList cs
    | .link _ _ cls cs => cls :: Html401NodeF.usedClassesList cs
    | .form _ _ _ cls cs => cls :: Html401NodeF.usedClassesList cs
    | .button _ _ cls cs => cls :: Html401NodeF.usedClassesList cs
    | .actionButton _ _ cls cs => cls :: Html401NodeF.usedClassesList cs
    | .img _ _ _ _ _ cls => [cls]
    | .input _ _ _ _ _ cls => [cls]
    | .table cls _ _ _ _ _ _ rows => cls :: Html401RowF.usedClassesList rows
    | .disclosureTrigger _ _ cls lbl => cls :: Html401NodeF.usedClassesList lbl
    | .disclosurePanel _ cls cs => cls :: Html401NodeF.usedClassesList cs
    | .tabTrigger _ _ _ _ cls lbl => cls :: Html401NodeF.usedClassesList lbl
    | .tabPanel _ _ cls cs => cls :: Html401NodeF.usedClassesList cs

  def Html401NodeF.usedClassesList {C W : Type} : List (Html401NodeF C W) → List C
    | [] => []
    | n :: ns => n.usedClasses ++ Html401NodeF.usedClassesList ns

  def Html401RowF.usedClasses {C W : Type} : Html401RowF C W → List C
    | .mk cells => Html401CellF.usedClassesList cells

  def Html401RowF.usedClassesList {C W : Type} : List (Html401RowF C W) → List C
    | [] => []
    | r :: rs => r.usedClasses ++ Html401RowF.usedClassesList rs

  def Html401CellF.usedClasses {C W : Type} : Html401CellF C W → List C
    | .mk _ cls _ _ _ _ _ body => cls :: Html401NodeF.usedClassesList body

  def Html401CellF.usedClassesList {C W : Type} : List (Html401CellF C W) → List C
    | [] => []
    | c :: cs => c.usedClasses ++ Html401CellF.usedClassesList cs
end

mutual
  def Html401NodeF.usedWidgets {C W : Type} : Html401NodeF C W → List W
    | .text _ => []
    | .br => []
    | .hr _ => []
    | .container _ _ _ cs => Html401NodeF.usedWidgetsList cs
    | .link _ _ _ cs => Html401NodeF.usedWidgetsList cs
    | .form _ _ _ _ cs => Html401NodeF.usedWidgetsList cs
    | .button _ _ _ cs => Html401NodeF.usedWidgetsList cs
    | .actionButton _ _ _ cs => Html401NodeF.usedWidgetsList cs
    | .img _ _ _ _ _ _ => []
    | .input _ _ _ _ _ _ => []
    | .table _ _ _ _ _ _ _ rows => Html401RowF.usedWidgetsList rows
    | .disclosureTrigger w _ _ lbl => w :: Html401NodeF.usedWidgetsList lbl
    | .disclosurePanel w _ cs => w :: Html401NodeF.usedWidgetsList cs
    | .tabTrigger w _ _ _ _ lbl => w :: Html401NodeF.usedWidgetsList lbl
    | .tabPanel w _ _ cs => w :: Html401NodeF.usedWidgetsList cs

  def Html401NodeF.usedWidgetsList {C W : Type} : List (Html401NodeF C W) → List W
    | [] => []
    | n :: ns => n.usedWidgets ++ Html401NodeF.usedWidgetsList ns

  def Html401RowF.usedWidgets {C W : Type} : Html401RowF C W → List W
    | .mk cells => Html401CellF.usedWidgetsList cells

  def Html401RowF.usedWidgetsList {C W : Type} : List (Html401RowF C W) → List W
    | [] => []
    | r :: rs => r.usedWidgets ++ Html401RowF.usedWidgetsList rs

  def Html401CellF.usedWidgets {C W : Type} : Html401CellF C W → List W
    | .mk _ _ _ _ _ _ _ body => Html401NodeF.usedWidgetsList body

  def Html401CellF.usedWidgetsList {C W : Type} : List (Html401CellF C W) → List W
    | [] => []
    | c :: cs => c.usedWidgets ++ Html401CellF.usedWidgetsList cs
end

mutual
  /-- Functorial map over class & widget references. -/
  def Html401NodeF.mapRefs {C₁ W₁ C₂ W₂ : Type} (fc : C₁ → C₂) (fw : W₁ → W₂) :
      Html401NodeF C₁ W₁ → Html401NodeF C₂ W₂
    | .text val => .text val
    | .br => .br
    | .hr cls => .hr (fc cls)
    | .container tag cls attrs cs => .container tag (fc cls) attrs (Html401NodeF.mapRefsList fc fw cs)
    | .link href hSafe cls cs => .link href hSafe (fc cls) (Html401NodeF.mapRefsList fc fw cs)
    | .form act hSafe meth cls cs => .form act hSafe meth (fc cls) (Html401NodeF.mapRefsList fc fw cs)
    | .button ty name cls cs => .button ty name (fc cls) (Html401NodeF.mapRefsList fc fw cs)
    | .actionButton href hSafe cls cs => .actionButton href hSafe (fc cls) (Html401NodeF.mapRefsList fc fw cs)
    | .img src hSafe alt w h cls => .img src hSafe alt w h (fc cls)
    | .input ty name val title chk cls => .input ty name val title chk (fc cls)
    | .table cls al cp cs bdr wp wpx rows => .table (fc cls) al cp cs bdr wp wpx (Html401RowF.mapRefsList fc fw rows)
    | .disclosureTrigger w io cls lbl =>
      .disclosureTrigger (fw w) io (fc cls) (Html401NodeF.mapRefsList fc fw lbl)
    | .disclosurePanel w cls cs =>
      .disclosurePanel (fw w) (fc cls) (Html401NodeF.mapRefsList fc fw cs)
    | .tabTrigger w idx cnt act cls lbl =>
      .tabTrigger (fw w) idx cnt act (fc cls) (Html401NodeF.mapRefsList fc fw lbl)
    | .tabPanel w idx cls cs =>
      .tabPanel (fw w) idx (fc cls) (Html401NodeF.mapRefsList fc fw cs)

  def Html401NodeF.mapRefsList {C₁ W₁ C₂ W₂ : Type} (fc : C₁ → C₂) (fw : W₁ → W₂) :
      List (Html401NodeF C₁ W₁) → List (Html401NodeF C₂ W₂)
    | [] => []
    | n :: ns => n.mapRefs fc fw :: Html401NodeF.mapRefsList fc fw ns

  def Html401RowF.mapRefs {C₁ W₁ C₂ W₂ : Type} (fc : C₁ → C₂) (fw : W₁ → W₂) :
      Html401RowF C₁ W₁ → Html401RowF C₂ W₂
    | .mk cells => .mk (Html401CellF.mapRefsList fc fw cells)

  def Html401RowF.mapRefsList {C₁ W₁ C₂ W₂ : Type} (fc : C₁ → C₂) (fw : W₁ → W₂) :
      List (Html401RowF C₁ W₁) → List (Html401RowF C₂ W₂)
    | [] => []
    | r :: rs => r.mapRefs fc fw :: Html401RowF.mapRefsList fc fw rs

  def Html401CellF.mapRefs {C₁ W₁ C₂ W₂ : Type} (fc : C₁ → C₂) (fw : W₁ → W₂) :
      Html401CellF C₁ W₁ → Html401CellF C₂ W₂
    | .mk col cls wp wpct ha va nw body => .mk col (fc cls) wp wpct ha va nw (Html401NodeF.mapRefsList fc fw body)

  def Html401CellF.mapRefsList {C₁ W₁ C₂ W₂ : Type} (fc : C₁ → C₂) (fw : W₁ → W₂) :
      List (Html401CellF C₁ W₁) → List (Html401CellF C₂ W₂)
    | [] => []
    | c :: cs => c.mapRefs fc fw :: Html401CellF.mapRefsList fc fw cs
end

mutual
  /-- Proof-carrying reference resolver mapping `(C, W)` into bounded `(C', W')`. -/
  def Html401NodeF.resolve {C W C' W' : Type}
      (poolC : List C) (poolW : List W)
      (fc : (c : C) → c ∈ poolC → C')
      (fw : (w : W) → w ∈ poolW → W') :
      (n : Html401NodeF C W) →
      (∀ c ∈ n.usedClasses, c ∈ poolC) →
      (∀ w ∈ n.usedWidgets, w ∈ poolW) →
      Html401NodeF C' W'
    | .text val, _, _ => .text val
    | .br, _, _ => .br
    | .hr cls, hc, _ =>
      .hr (fc cls (hc cls (List.Mem.head [])))
    | .container tag cls attrs cs, hc, hw =>
      .container tag
        (fc cls (hc cls (List.Mem.head _)))
        attrs
        (Html401NodeF.resolveList poolC poolW fc fw cs
          (fun c hm => hc c (List.Mem.tail cls hm))
          hw)
    | .link href hSafe cls cs, hc, hw =>
      .link href hSafe
        (fc cls (hc cls (List.Mem.head _)))
        (Html401NodeF.resolveList poolC poolW fc fw cs
          (fun c hm => hc c (List.Mem.tail cls hm))
          hw)
    | .form act hSafe meth cls cs, hc, hw =>
      .form act hSafe meth
        (fc cls (hc cls (List.Mem.head _)))
        (Html401NodeF.resolveList poolC poolW fc fw cs
          (fun c hm => hc c (List.Mem.tail cls hm))
          hw)
    | .button ty name cls cs, hc, hw =>
      .button ty name
        (fc cls (hc cls (List.Mem.head _)))
        (Html401NodeF.resolveList poolC poolW fc fw cs
          (fun c hm => hc c (List.Mem.tail cls hm))
          hw)
    | .actionButton href hSafe cls cs, hc, hw =>
      .actionButton href hSafe
        (fc cls (hc cls (List.Mem.head _)))
        (Html401NodeF.resolveList poolC poolW fc fw cs
          (fun c hm => hc c (List.Mem.tail cls hm))
          hw)
    | .img src hSafe alt w h cls, hc, _ =>
      .img src hSafe alt w h (fc cls (hc cls (List.Mem.head [])))
    | .input ty name val title chk cls, hc, _ =>
      .input ty name val title chk (fc cls (hc cls (List.Mem.head [])))
    | .table cls al cp cs bdr wp wpx rows, hc, hw =>
      .table
        (fc cls (hc cls (List.Mem.head _)))
        al cp cs bdr wp wpx
        (Html401RowF.resolveList poolC poolW fc fw rows
          (fun c hm => hc c (List.Mem.tail cls hm))
          hw)
    | .disclosureTrigger w io cls lbl, hc, hw =>
      .disclosureTrigger
        (fw w (hw w (List.Mem.head _)))
        io
        (fc cls (hc cls (List.Mem.head _)))
        (Html401NodeF.resolveList poolC poolW fc fw lbl
          (fun c hm => hc c (List.Mem.tail cls hm))
          (fun x hm => hw x (List.Mem.tail w hm)))
    | .disclosurePanel w cls cs, hc, hw =>
      .disclosurePanel
        (fw w (hw w (List.Mem.head _)))
        (fc cls (hc cls (List.Mem.head _)))
        (Html401NodeF.resolveList poolC poolW fc fw cs
          (fun c hm => hc c (List.Mem.tail cls hm))
          (fun x hm => hw x (List.Mem.tail w hm)))
    | .tabTrigger w idx cnt act cls lbl, hc, hw =>
      .tabTrigger
        (fw w (hw w (List.Mem.head _)))
        idx cnt act
        (fc cls (hc cls (List.Mem.head _)))
        (Html401NodeF.resolveList poolC poolW fc fw lbl
          (fun c hm => hc c (List.Mem.tail cls hm))
          (fun x hm => hw x (List.Mem.tail w hm)))
    | .tabPanel w idx cls cs, hc, hw =>
      .tabPanel
        (fw w (hw w (List.Mem.head _)))
        idx
        (fc cls (hc cls (List.Mem.head _)))
        (Html401NodeF.resolveList poolC poolW fc fw cs
          (fun c hm => hc c (List.Mem.tail cls hm))
          (fun x hm => hw x (List.Mem.tail w hm)))

  def Html401NodeF.resolveList {C W C' W' : Type}
      (poolC : List C) (poolW : List W)
      (fc : (c : C) → c ∈ poolC → C')
      (fw : (w : W) → w ∈ poolW → W') :
      (ns : List (Html401NodeF C W)) →
      (∀ c ∈ Html401NodeF.usedClassesList ns, c ∈ poolC) →
      (∀ w ∈ Html401NodeF.usedWidgetsList ns, w ∈ poolW) →
      List (Html401NodeF C' W')
    | [], _, _ => []
    | n :: ns, hc, hw =>
      n.resolve poolC poolW fc fw
        (fun c hm => hc c (List.mem_append_left _ hm))
        (fun w hm => hw w (List.mem_append_left _ hm)) ::
      Html401NodeF.resolveList poolC poolW fc fw ns
        (fun c hm => hc c (List.mem_append_right _ hm))
        (fun w hm => hw w (List.mem_append_right _ hm))

  def Html401RowF.resolve {C W C' W' : Type}
      (poolC : List C) (poolW : List W)
      (fc : (c : C) → c ∈ poolC → C')
      (fw : (w : W) → w ∈ poolW → W') :
      (r : Html401RowF C W) →
      (∀ c ∈ r.usedClasses, c ∈ poolC) →
      (∀ w ∈ r.usedWidgets, w ∈ poolW) →
      Html401RowF C' W'
    | .mk cells, hc, hw =>
      .mk (Html401CellF.resolveList poolC poolW fc fw cells hc hw)

  def Html401RowF.resolveList {C W C' W' : Type}
      (poolC : List C) (poolW : List W)
      (fc : (c : C) → c ∈ poolC → C')
      (fw : (w : W) → w ∈ poolW → W') :
      (rs : List (Html401RowF C W)) →
      (∀ c ∈ Html401RowF.usedClassesList rs, c ∈ poolC) →
      (∀ w ∈ Html401RowF.usedWidgetsList rs, w ∈ poolW) →
      List (Html401RowF C' W')
    | [], _, _ => []
    | r :: rs, hc, hw =>
      r.resolve poolC poolW fc fw
        (fun c hm => hc c (List.mem_append_left _ hm))
        (fun w hm => hw w (List.mem_append_left _ hm)) ::
      Html401RowF.resolveList poolC poolW fc fw rs
        (fun c hm => hc c (List.mem_append_right _ hm))
        (fun w hm => hw w (List.mem_append_right _ hm))

  def Html401CellF.resolve {C W C' W' : Type}
      (poolC : List C) (poolW : List W)
      (fc : (c : C) → c ∈ poolC → C')
      (fw : (w : W) → w ∈ poolW → W') :
      (cell : Html401CellF C W) →
      (∀ c ∈ cell.usedClasses, c ∈ poolC) →
      (∀ w ∈ cell.usedWidgets, w ∈ poolW) →
      Html401CellF C' W'
    | .mk col cls wp wpct ha va nw body, hc, hw =>
      .mk col
        (fc cls (hc cls (List.Mem.head _)))
        wp wpct ha va nw
        (Html401NodeF.resolveList poolC poolW fc fw body
          (fun c hm => hc c (List.Mem.tail cls hm))
          hw)

  def Html401CellF.resolveList {C W C' W' : Type}
      (poolC : List C) (poolW : List W)
      (fc : (c : C) → c ∈ poolC → C')
      (fw : (w : W) → w ∈ poolW → W') :
      (cs : List (Html401CellF C W)) →
      (∀ c ∈ Html401CellF.usedClassesList cs, c ∈ poolC) →
      (∀ w ∈ Html401CellF.usedWidgetsList cs, w ∈ poolW) →
      List (Html401CellF C' W')
    | [], _, _ => []
    | c :: cs, hc, hw =>
      c.resolve poolC poolW fc fw
        (fun x hm => hc x (List.mem_append_left _ hm))
        (fun w hm => hw w (List.mem_append_left _ hm)) ::
      Html401CellF.resolveList poolC poolW fc fw cs
        (fun x hm => hc x (List.mem_append_right _ hm))
        (fun w hm => hw w (List.mem_append_right _ hm))
end

/-! ### Generic Preservation Theorems for `resolve` -/

mutual
  theorem Html401NodeF.visibleTexts_resolve {C W C' W' : Type}
      (poolC : List C) (poolW : List W)
      (fc : (c : C) → c ∈ poolC → C') (fw : (w : W) → w ∈ poolW → W') :
      ∀ (n : Html401NodeF C W) hc hw,
        (n.resolve poolC poolW fc fw hc hw).visibleTexts = n.visibleTexts
    | .text _, _, _ => rfl
    | .br, _, _ => rfl
    | .hr _, _, _ => rfl
    | .container _ _ _ cs, _, hw =>
      Html401NodeF.visibleTextsList_resolve poolC poolW fc fw cs _ hw
    | .link _ _ _ cs, _, hw =>
      Html401NodeF.visibleTextsList_resolve poolC poolW fc fw cs _ hw
    | .form _ _ _ _ cs, _, hw =>
      Html401NodeF.visibleTextsList_resolve poolC poolW fc fw cs _ hw
    | .button _ _ _ cs, _, hw =>
      Html401NodeF.visibleTextsList_resolve poolC poolW fc fw cs _ hw
    | .actionButton _ _ _ cs, _, hw =>
      Html401NodeF.visibleTextsList_resolve poolC poolW fc fw cs _ hw
    | .img _ _ _ _ _ _, _, _ => rfl
    | .input _ _ _ _ _ _, _, _ => rfl
    | .table _ _ _ _ _ _ _ rows, _, hw =>
      Html401RowF.visibleTextsList_resolve poolC poolW fc fw rows _ hw
    | .disclosureTrigger _ _ _ lbl, _, _ =>
      Html401NodeF.visibleTextsList_resolve poolC poolW fc fw lbl _ _
    | .disclosurePanel _ _ cs, _, _ =>
      Html401NodeF.visibleTextsList_resolve poolC poolW fc fw cs _ _
    | .tabTrigger _ _ _ _ _ lbl, _, _ =>
      Html401NodeF.visibleTextsList_resolve poolC poolW fc fw lbl _ _
    | .tabPanel _ _ _ cs, _, _ =>
      Html401NodeF.visibleTextsList_resolve poolC poolW fc fw cs _ _

  theorem Html401NodeF.visibleTextsList_resolve {C W C' W' : Type}
      (poolC : List C) (poolW : List W)
      (fc : (c : C) → c ∈ poolC → C') (fw : (w : W) → w ∈ poolW → W') :
      ∀ (ns : List (Html401NodeF C W)) hc hw,
        Html401NodeF.visibleTextsList (Html401NodeF.resolveList poolC poolW fc fw ns hc hw) =
          Html401NodeF.visibleTextsList ns
    | [], _, _ => rfl
    | n :: ns, hc, hw => by
      simp only [Html401NodeF.resolveList, Html401NodeF.visibleTextsList]
      rw [Html401NodeF.visibleTexts_resolve, Html401NodeF.visibleTextsList_resolve]

  theorem Html401RowF.visibleTexts_resolve {C W C' W' : Type}
      (poolC : List C) (poolW : List W)
      (fc : (c : C) → c ∈ poolC → C') (fw : (w : W) → w ∈ poolW → W') :
      ∀ (r : Html401RowF C W) hc hw,
        (r.resolve poolC poolW fc fw hc hw).visibleTexts = r.visibleTexts
    | .mk cells, hc, hw =>
      Html401CellF.visibleTextsList_resolve poolC poolW fc fw cells hc hw

  theorem Html401RowF.visibleTextsList_resolve {C W C' W' : Type}
      (poolC : List C) (poolW : List W)
      (fc : (c : C) → c ∈ poolC → C') (fw : (w : W) → w ∈ poolW → W') :
      ∀ (rs : List (Html401RowF C W)) hc hw,
        Html401RowF.visibleTextsList (Html401RowF.resolveList poolC poolW fc fw rs hc hw) =
          Html401RowF.visibleTextsList rs
    | [], _, _ => rfl
    | r :: rs, hc, hw => by
      simp only [Html401RowF.resolveList, Html401RowF.visibleTextsList]
      rw [Html401RowF.visibleTexts_resolve, Html401RowF.visibleTextsList_resolve]

  theorem Html401CellF.visibleTexts_resolve {C W C' W' : Type}
      (poolC : List C) (poolW : List W)
      (fc : (c : C) → c ∈ poolC → C') (fw : (w : W) → w ∈ poolW → W') :
      ∀ (cell : Html401CellF C W) hc hw,
        (cell.resolve poolC poolW fc fw hc hw).visibleTexts = cell.visibleTexts
    | .mk _ _ _ _ _ _ _ body, _, hw =>
      Html401NodeF.visibleTextsList_resolve poolC poolW fc fw body _ hw

  theorem Html401CellF.visibleTextsList_resolve {C W C' W' : Type}
      (poolC : List C) (poolW : List W)
      (fc : (c : C) → c ∈ poolC → C') (fw : (w : W) → w ∈ poolW → W') :
      ∀ (cs : List (Html401CellF C W)) hc hw,
        Html401CellF.visibleTextsList (Html401CellF.resolveList poolC poolW fc fw cs hc hw) =
          Html401CellF.visibleTextsList cs
    | [], _, _ => rfl
    | c :: cs, hc, hw => by
      simp only [Html401CellF.resolveList, Html401CellF.visibleTextsList]
      rw [Html401CellF.visibleTexts_resolve, Html401CellF.visibleTextsList_resolve]
end

mutual
  theorem Html401NodeF.links_resolve {C W C' W' : Type}
      (poolC : List C) (poolW : List W)
      (fc : (c : C) → c ∈ poolC → C') (fw : (w : W) → w ∈ poolW → W') :
      ∀ (n : Html401NodeF C W) hc hw,
        (n.resolve poolC poolW fc fw hc hw).links = n.links
    | .text _, _, _ => rfl
    | .br, _, _ => rfl
    | .hr _, _, _ => rfl
    | .container _ _ _ cs, _, hw =>
      Html401NodeF.linksList_resolve poolC poolW fc fw cs _ hw
    | .link _ _ _ cs, _, hw => by
      simp only [Html401NodeF.resolve, Html401NodeF.links]
      rw [Html401NodeF.linksList_resolve]
    | .form _ _ _ _ cs, _, hw =>
      Html401NodeF.linksList_resolve poolC poolW fc fw cs _ hw
    | .button _ _ _ cs, _, hw =>
      Html401NodeF.linksList_resolve poolC poolW fc fw cs _ hw
    | .actionButton _ _ _ cs, _, hw =>
      Html401NodeF.linksList_resolve poolC poolW fc fw cs _ hw
    | .img _ _ _ _ _ _, _, _ => rfl
    | .input _ _ _ _ _ _, _, _ => rfl
    | .table _ _ _ _ _ _ _ rows, _, hw =>
      Html401RowF.linksList_resolve poolC poolW fc fw rows _ hw
    | .disclosureTrigger _ _ _ lbl, _, _ =>
      Html401NodeF.linksList_resolve poolC poolW fc fw lbl _ _
    | .disclosurePanel _ _ cs, _, _ =>
      Html401NodeF.linksList_resolve poolC poolW fc fw cs _ _
    | .tabTrigger _ _ _ _ _ lbl, _, _ =>
      Html401NodeF.linksList_resolve poolC poolW fc fw lbl _ _
    | .tabPanel _ _ _ cs, _, _ =>
      Html401NodeF.linksList_resolve poolC poolW fc fw cs _ _

  theorem Html401NodeF.linksList_resolve {C W C' W' : Type}
      (poolC : List C) (poolW : List W)
      (fc : (c : C) → c ∈ poolC → C') (fw : (w : W) → w ∈ poolW → W') :
      ∀ (ns : List (Html401NodeF C W)) hc hw,
        Html401NodeF.linksList (Html401NodeF.resolveList poolC poolW fc fw ns hc hw) =
          Html401NodeF.linksList ns
    | [], _, _ => rfl
    | n :: ns, hc, hw => by
      simp only [Html401NodeF.resolveList, Html401NodeF.linksList]
      rw [Html401NodeF.links_resolve, Html401NodeF.linksList_resolve]

  theorem Html401RowF.links_resolve {C W C' W' : Type}
      (poolC : List C) (poolW : List W)
      (fc : (c : C) → c ∈ poolC → C') (fw : (w : W) → w ∈ poolW → W') :
      ∀ (r : Html401RowF C W) hc hw,
        (r.resolve poolC poolW fc fw hc hw).links = r.links
    | .mk cells, hc, hw =>
      Html401CellF.linksList_resolve poolC poolW fc fw cells hc hw

  theorem Html401RowF.linksList_resolve {C W C' W' : Type}
      (poolC : List C) (poolW : List W)
      (fc : (c : C) → c ∈ poolC → C') (fw : (w : W) → w ∈ poolW → W') :
      ∀ (rs : List (Html401RowF C W)) hc hw,
        Html401RowF.linksList (Html401RowF.resolveList poolC poolW fc fw rs hc hw) =
          Html401RowF.linksList rs
    | [], _, _ => rfl
    | r :: rs, hc, hw => by
      simp only [Html401RowF.resolveList, Html401RowF.linksList]
      rw [Html401RowF.links_resolve, Html401RowF.linksList_resolve]

  theorem Html401CellF.links_resolve {C W C' W' : Type}
      (poolC : List C) (poolW : List W)
      (fc : (c : C) → c ∈ poolC → C') (fw : (w : W) → w ∈ poolW → W') :
      ∀ (cell : Html401CellF C W) hc hw,
        (cell.resolve poolC poolW fc fw hc hw).links = cell.links
    | .mk _ _ _ _ _ _ _ body, _, hw =>
      Html401NodeF.linksList_resolve poolC poolW fc fw body _ hw

  theorem Html401CellF.linksList_resolve {C W C' W' : Type}
      (poolC : List C) (poolW : List W)
      (fc : (c : C) → c ∈ poolC → C') (fw : (w : W) → w ∈ poolW → W') :
      ∀ (cs : List (Html401CellF C W)) hc hw,
        Html401CellF.linksList (Html401CellF.resolveList poolC poolW fc fw cs hc hw) =
          Html401CellF.linksList cs
    | [], _, _ => rfl
    | c :: cs, hc, hw => by
      simp only [Html401CellF.resolveList, Html401CellF.linksList]
      rw [Html401CellF.links_resolve, Html401CellF.linksList_resolve]
end

mutual
  /-- Exact round-trip soundness: looking up every resolved class & widget ID recovers the exact Phase 1 AST! -/
  theorem Html401NodeF.mapRefs_resolve {C W C' W' : Type}
      (poolC : List C) (poolW : List W)
      (fc : (c : C) → c ∈ poolC → C') (fw : (w : W) → w ∈ poolW → W')
      (gc : C' → C) (gw : W' → W)
      (hgc : ∀ c hm, gc (fc c hm) = c) (hgw : ∀ w hm, gw (fw w hm) = w) :
      ∀ (n : Html401NodeF C W) hc hw,
        (n.resolve poolC poolW fc fw hc hw).mapRefs gc gw = n
    | .text _, _, _ => rfl
    | .br, _, _ => rfl
    | .hr cls, hc, _ => by
      simp only [Html401NodeF.resolve, Html401NodeF.mapRefs, hgc]
    | .container tag cls attrs cs, hc, hw => by
      simp only [Html401NodeF.resolve, Html401NodeF.mapRefs, hgc]
      rw [Html401NodeF.mapRefsList_resolve poolC poolW fc fw gc gw hgc hgw]
    | .link href hSafe cls cs, hc, hw => by
      simp only [Html401NodeF.resolve, Html401NodeF.mapRefs, hgc]
      rw [Html401NodeF.mapRefsList_resolve poolC poolW fc fw gc gw hgc hgw]
    | .form act hSafe meth cls cs, hc, hw => by
      simp only [Html401NodeF.resolve, Html401NodeF.mapRefs, hgc]
      rw [Html401NodeF.mapRefsList_resolve poolC poolW fc fw gc gw hgc hgw]
    | .button ty name cls cs, hc, hw => by
      simp only [Html401NodeF.resolve, Html401NodeF.mapRefs, hgc]
      rw [Html401NodeF.mapRefsList_resolve poolC poolW fc fw gc gw hgc hgw]
    | .actionButton href hSafe cls cs, hc, hw => by
      simp only [Html401NodeF.resolve, Html401NodeF.mapRefs, hgc]
      rw [Html401NodeF.mapRefsList_resolve poolC poolW fc fw gc gw hgc hgw]
    | .img src hSafe alt w h cls, hc, _ => by
      simp only [Html401NodeF.resolve, Html401NodeF.mapRefs, hgc]
    | .input ty name val title chk cls, hc, _ => by
      simp only [Html401NodeF.resolve, Html401NodeF.mapRefs, hgc]
    | .table cls al cp cs bdr wp wpx rows, hc, hw => by
      simp only [Html401NodeF.resolve, Html401NodeF.mapRefs, hgc]
      rw [Html401RowF.mapRefsList_resolve poolC poolW fc fw gc gw hgc hgw]
    | .disclosureTrigger w io cls lbl, hc, hw => by
      simp only [Html401NodeF.resolve, Html401NodeF.mapRefs, hgc, hgw]
      rw [Html401NodeF.mapRefsList_resolve poolC poolW fc fw gc gw hgc hgw]
    | .disclosurePanel w cls cs, hc, hw => by
      simp only [Html401NodeF.resolve, Html401NodeF.mapRefs, hgc, hgw]
      rw [Html401NodeF.mapRefsList_resolve poolC poolW fc fw gc gw hgc hgw]
    | .tabTrigger w idx cnt act cls lbl, hc, hw => by
      simp only [Html401NodeF.resolve, Html401NodeF.mapRefs, hgc, hgw]
      rw [Html401NodeF.mapRefsList_resolve poolC poolW fc fw gc gw hgc hgw]
    | .tabPanel w idx cls cs, hc, hw => by
      simp only [Html401NodeF.resolve, Html401NodeF.mapRefs, hgc, hgw]
      rw [Html401NodeF.mapRefsList_resolve poolC poolW fc fw gc gw hgc hgw]

  theorem Html401NodeF.mapRefsList_resolve {C W C' W' : Type}
      (poolC : List C) (poolW : List W)
      (fc : (c : C) → c ∈ poolC → C') (fw : (w : W) → w ∈ poolW → W')
      (gc : C' → C) (gw : W' → W)
      (hgc : ∀ c hm, gc (fc c hm) = c) (hgw : ∀ w hm, gw (fw w hm) = w) :
      ∀ (ns : List (Html401NodeF C W)) hc hw,
        Html401NodeF.mapRefsList gc gw (Html401NodeF.resolveList poolC poolW fc fw ns hc hw) = ns
    | [], _, _ => rfl
    | n :: ns, hc, hw => by
      simp only [Html401NodeF.resolveList, Html401NodeF.mapRefsList]
      rw [Html401NodeF.mapRefs_resolve poolC poolW fc fw gc gw hgc hgw,
          Html401NodeF.mapRefsList_resolve poolC poolW fc fw gc gw hgc hgw]

  theorem Html401RowF.mapRefs_resolve {C W C' W' : Type}
      (poolC : List C) (poolW : List W)
      (fc : (c : C) → c ∈ poolC → C') (fw : (w : W) → w ∈ poolW → W')
      (gc : C' → C) (gw : W' → W)
      (hgc : ∀ c hm, gc (fc c hm) = c) (hgw : ∀ w hm, gw (fw w hm) = w) :
      ∀ (r : Html401RowF C W) hc hw,
        (r.resolve poolC poolW fc fw hc hw).mapRefs gc gw = r
    | .mk cells, hc, hw => by
      simp only [Html401RowF.resolve, Html401RowF.mapRefs]
      rw [Html401CellF.mapRefsList_resolve poolC poolW fc fw gc gw hgc hgw]

  theorem Html401RowF.mapRefsList_resolve {C W C' W' : Type}
      (poolC : List C) (poolW : List W)
      (fc : (c : C) → c ∈ poolC → C') (fw : (w : W) → w ∈ poolW → W')
      (gc : C' → C) (gw : W' → W)
      (hgc : ∀ c hm, gc (fc c hm) = c) (hgw : ∀ w hm, gw (fw w hm) = w) :
      ∀ (rs : List (Html401RowF C W)) hc hw,
        Html401RowF.mapRefsList gc gw (Html401RowF.resolveList poolC poolW fc fw rs hc hw) = rs
    | [], _, _ => rfl
    | r :: rs, hc, hw => by
      simp only [Html401RowF.resolveList, Html401RowF.mapRefsList]
      rw [Html401RowF.mapRefs_resolve poolC poolW fc fw gc gw hgc hgw,
          Html401RowF.mapRefsList_resolve poolC poolW fc fw gc gw hgc hgw]

  theorem Html401CellF.mapRefs_resolve {C W C' W' : Type}
      (poolC : List C) (poolW : List W)
      (fc : (c : C) → c ∈ poolC → C') (fw : (w : W) → w ∈ poolW → W')
      (gc : C' → C) (gw : W' → W)
      (hgc : ∀ c hm, gc (fc c hm) = c) (hgw : ∀ w hm, gw (fw w hm) = w) :
      ∀ (cell : Html401CellF C W) hc hw,
        (cell.resolve poolC poolW fc fw hc hw).mapRefs gc gw = cell
    | .mk col cls wp wpct ha va nw body, hc, hw => by
      simp only [Html401CellF.resolve, Html401CellF.mapRefs, hgc]
      rw [Html401NodeF.mapRefsList_resolve poolC poolW fc fw gc gw hgc hgw]

  theorem Html401CellF.mapRefsList_resolve {C W C' W' : Type}
      (poolC : List C) (poolW : List W)
      (fc : (c : C) → c ∈ poolC → C') (fw : (w : W) → w ∈ poolW → W')
      (gc : C' → C) (gw : W' → W)
      (hgc : ∀ c hm, gc (fc c hm) = c) (hgw : ∀ w hm, gw (fw w hm) = w) :
      ∀ (cs : List (Html401CellF C W)) hc hw,
        Html401CellF.mapRefsList gc gw (Html401CellF.resolveList poolC poolW fc fw cs hc hw) = cs
    | [], _, _ => rfl
    | c :: cs, hc, hw => by
      simp only [Html401CellF.resolveList, Html401CellF.mapRefsList]
      rw [Html401CellF.mapRefs_resolve poolC poolW fc fw gc gw hgc hgw,
          Html401CellF.mapRefsList_resolve poolC poolW fc fw gc gw hgc hgw]
end

/-! ### Functoriality of `mapRefs` on Texts, Links, and Used Classes -/

mutual
  theorem Html401NodeF.visibleTexts_mapRefs {C₁ W₁ C₂ W₂ : Type}
      (fc : C₁ → C₂) (fw : W₁ → W₂) :
      ∀ (n : Html401NodeF C₁ W₁), (n.mapRefs fc fw).visibleTexts = n.visibleTexts
    | .text _ => rfl
    | .br => rfl
    | .hr _ => rfl
    | .container _ _ _ cs => Html401NodeF.visibleTextsList_mapRefs fc fw cs
    | .link _ _ _ cs => Html401NodeF.visibleTextsList_mapRefs fc fw cs
    | .form _ _ _ _ cs => Html401NodeF.visibleTextsList_mapRefs fc fw cs
    | .button _ _ _ cs => Html401NodeF.visibleTextsList_mapRefs fc fw cs
    | .actionButton _ _ _ cs => Html401NodeF.visibleTextsList_mapRefs fc fw cs
    | .img _ _ _ _ _ _ => rfl
    | .input _ _ _ _ _ _ => rfl
    | .table _ _ _ _ _ _ _ rows => Html401RowF.visibleTextsList_mapRefs fc fw rows
    | .disclosureTrigger _ _ _ lbl => Html401NodeF.visibleTextsList_mapRefs fc fw lbl
    | .disclosurePanel _ _ cs => Html401NodeF.visibleTextsList_mapRefs fc fw cs
    | .tabTrigger _ _ _ _ _ lbl => Html401NodeF.visibleTextsList_mapRefs fc fw lbl
    | .tabPanel _ _ _ cs => Html401NodeF.visibleTextsList_mapRefs fc fw cs

  theorem Html401NodeF.visibleTextsList_mapRefs {C₁ W₁ C₂ W₂ : Type}
      (fc : C₁ → C₂) (fw : W₁ → W₂) :
      ∀ (ns : List (Html401NodeF C₁ W₁)),
        Html401NodeF.visibleTextsList (Html401NodeF.mapRefsList fc fw ns) =
          Html401NodeF.visibleTextsList ns
    | [] => rfl
    | n :: ns => by
      simp only [Html401NodeF.mapRefsList, Html401NodeF.visibleTextsList]
      rw [Html401NodeF.visibleTexts_mapRefs, Html401NodeF.visibleTextsList_mapRefs]

  theorem Html401RowF.visibleTexts_mapRefs {C₁ W₁ C₂ W₂ : Type}
      (fc : C₁ → C₂) (fw : W₁ → W₂) :
      ∀ (r : Html401RowF C₁ W₁), (r.mapRefs fc fw).visibleTexts = r.visibleTexts
    | .mk cells => Html401CellF.visibleTextsList_mapRefs fc fw cells

  theorem Html401RowF.visibleTextsList_mapRefs {C₁ W₁ C₂ W₂ : Type}
      (fc : C₁ → C₂) (fw : W₁ → W₂) :
      ∀ (rs : List (Html401RowF C₁ W₁)),
        Html401RowF.visibleTextsList (Html401RowF.mapRefsList fc fw rs) =
          Html401RowF.visibleTextsList rs
    | [] => rfl
    | r :: rs => by
      simp only [Html401RowF.mapRefsList, Html401RowF.visibleTextsList]
      rw [Html401RowF.visibleTexts_mapRefs, Html401RowF.visibleTextsList_mapRefs]

  theorem Html401CellF.visibleTexts_mapRefs {C₁ W₁ C₂ W₂ : Type}
      (fc : C₁ → C₂) (fw : W₁ → W₂) :
      ∀ (c : Html401CellF C₁ W₁), (c.mapRefs fc fw).visibleTexts = c.visibleTexts
    | .mk _ _ _ _ _ _ _ body => Html401NodeF.visibleTextsList_mapRefs fc fw body

  theorem Html401CellF.visibleTextsList_mapRefs {C₁ W₁ C₂ W₂ : Type}
      (fc : C₁ → C₂) (fw : W₁ → W₂) :
      ∀ (cs : List (Html401CellF C₁ W₁)),
        Html401CellF.visibleTextsList (Html401CellF.mapRefsList fc fw cs) =
          Html401CellF.visibleTextsList cs
    | [] => rfl
    | c :: cs => by
      simp only [Html401CellF.mapRefsList, Html401CellF.visibleTextsList]
      rw [Html401CellF.visibleTexts_mapRefs, Html401CellF.visibleTextsList_mapRefs]
end

mutual
  theorem Html401NodeF.links_mapRefs {C₁ W₁ C₂ W₂ : Type}
      (fc : C₁ → C₂) (fw : W₁ → W₂) :
      ∀ (n : Html401NodeF C₁ W₁), (n.mapRefs fc fw).links = n.links
    | .text _ => rfl
    | .br => rfl
    | .hr _ => rfl
    | .container _ _ _ cs => Html401NodeF.linksList_mapRefs fc fw cs
    | .link _ _ _ cs => by
      simp only [Html401NodeF.mapRefs, Html401NodeF.links]
      rw [Html401NodeF.linksList_mapRefs]
    | .form _ _ _ _ cs => Html401NodeF.linksList_mapRefs fc fw cs
    | .button _ _ _ cs => Html401NodeF.linksList_mapRefs fc fw cs
    | .actionButton _ _ _ cs => Html401NodeF.linksList_mapRefs fc fw cs
    | .img _ _ _ _ _ _ => rfl
    | .input _ _ _ _ _ _ => rfl
    | .table _ _ _ _ _ _ _ rows => Html401RowF.linksList_mapRefs fc fw rows
    | .disclosureTrigger _ _ _ lbl => Html401NodeF.linksList_mapRefs fc fw lbl
    | .disclosurePanel _ _ cs => Html401NodeF.linksList_mapRefs fc fw cs
    | .tabTrigger _ _ _ _ _ lbl => Html401NodeF.linksList_mapRefs fc fw lbl
    | .tabPanel _ _ _ cs => Html401NodeF.linksList_mapRefs fc fw cs

  theorem Html401NodeF.linksList_mapRefs {C₁ W₁ C₂ W₂ : Type}
      (fc : C₁ → C₂) (fw : W₁ → W₂) :
      ∀ (ns : List (Html401NodeF C₁ W₁)),
        Html401NodeF.linksList (Html401NodeF.mapRefsList fc fw ns) =
          Html401NodeF.linksList ns
    | [] => rfl
    | n :: ns => by
      simp only [Html401NodeF.mapRefsList, Html401NodeF.linksList]
      rw [Html401NodeF.links_mapRefs, Html401NodeF.linksList_mapRefs]

  theorem Html401RowF.links_mapRefs {C₁ W₁ C₂ W₂ : Type}
      (fc : C₁ → C₂) (fw : W₁ → W₂) :
      ∀ (r : Html401RowF C₁ W₁), (r.mapRefs fc fw).links = r.links
    | .mk cells => Html401CellF.linksList_mapRefs fc fw cells

  theorem Html401RowF.linksList_mapRefs {C₁ W₁ C₂ W₂ : Type}
      (fc : C₁ → C₂) (fw : W₁ → W₂) :
      ∀ (rs : List (Html401RowF C₁ W₁)),
        Html401RowF.linksList (Html401RowF.mapRefsList fc fw rs) =
          Html401RowF.linksList rs
    | [] => rfl
    | r :: rs => by
      simp only [Html401RowF.mapRefsList, Html401RowF.linksList]
      rw [Html401RowF.links_mapRefs, Html401RowF.linksList_mapRefs]

  theorem Html401CellF.links_mapRefs {C₁ W₁ C₂ W₂ : Type}
      (fc : C₁ → C₂) (fw : W₁ → W₂) :
      ∀ (c : Html401CellF C₁ W₁), (c.mapRefs fc fw).links = c.links
    | .mk _ _ _ _ _ _ _ body => Html401NodeF.linksList_mapRefs fc fw body

  theorem Html401CellF.linksList_mapRefs {C₁ W₁ C₂ W₂ : Type}
      (fc : C₁ → C₂) (fw : W₁ → W₂) :
      ∀ (cs : List (Html401CellF C₁ W₁)),
        Html401CellF.linksList (Html401CellF.mapRefsList fc fw cs) =
          Html401CellF.linksList cs
    | [] => rfl
    | c :: cs => by
      simp only [Html401CellF.mapRefsList, Html401CellF.linksList]
      rw [Html401CellF.links_mapRefs, Html401CellF.linksList_mapRefs]
end

mutual
  theorem Html401NodeF.usedClasses_mapRefs {C₁ W₁ C₂ W₂ : Type}
      (fc : C₁ → C₂) (fw : W₁ → W₂) :
      ∀ (n : Html401NodeF C₁ W₁), (n.mapRefs fc fw).usedClasses = n.usedClasses.map fc
    | .text _ => rfl
    | .br => rfl
    | .hr _ => rfl
    | .container _ _ _ cs => by
      simp only [Html401NodeF.mapRefs, Html401NodeF.usedClasses, List.map_cons]
      rw [Html401NodeF.usedClassesList_mapRefs]
    | .link _ _ _ cs => by
      simp only [Html401NodeF.mapRefs, Html401NodeF.usedClasses, List.map_cons]
      rw [Html401NodeF.usedClassesList_mapRefs]
    | .form _ _ _ _ cs => by
      simp only [Html401NodeF.mapRefs, Html401NodeF.usedClasses, List.map_cons]
      rw [Html401NodeF.usedClassesList_mapRefs]
    | .button _ _ _ cs => by
      simp only [Html401NodeF.mapRefs, Html401NodeF.usedClasses, List.map_cons]
      rw [Html401NodeF.usedClassesList_mapRefs]
    | .actionButton _ _ _ cs => by
      simp only [Html401NodeF.mapRefs, Html401NodeF.usedClasses, List.map_cons]
      rw [Html401NodeF.usedClassesList_mapRefs]
    | .img _ _ _ _ _ _ => rfl
    | .input _ _ _ _ _ _ => rfl
    | .table _ _ _ _ _ _ _ rows => by
      simp only [Html401NodeF.mapRefs, Html401NodeF.usedClasses, List.map_cons]
      rw [Html401RowF.usedClassesList_mapRefs]
    | .disclosureTrigger _ _ _ lbl => by
      simp only [Html401NodeF.mapRefs, Html401NodeF.usedClasses, List.map_cons]
      rw [Html401NodeF.usedClassesList_mapRefs]
    | .disclosurePanel _ _ cs => by
      simp only [Html401NodeF.mapRefs, Html401NodeF.usedClasses, List.map_cons]
      rw [Html401NodeF.usedClassesList_mapRefs]
    | .tabTrigger _ _ _ _ _ lbl => by
      simp only [Html401NodeF.mapRefs, Html401NodeF.usedClasses, List.map_cons]
      rw [Html401NodeF.usedClassesList_mapRefs]
    | .tabPanel _ _ _ cs => by
      simp only [Html401NodeF.mapRefs, Html401NodeF.usedClasses, List.map_cons]
      rw [Html401NodeF.usedClassesList_mapRefs]

  theorem Html401NodeF.usedClassesList_mapRefs {C₁ W₁ C₂ W₂ : Type}
      (fc : C₁ → C₂) (fw : W₁ → W₂) :
      ∀ (ns : List (Html401NodeF C₁ W₁)),
        Html401NodeF.usedClassesList (Html401NodeF.mapRefsList fc fw ns) =
          (Html401NodeF.usedClassesList ns).map fc
    | [] => rfl
    | n :: ns => by
      simp only [Html401NodeF.mapRefsList, Html401NodeF.usedClassesList, List.map_append]
      rw [Html401NodeF.usedClasses_mapRefs, Html401NodeF.usedClassesList_mapRefs]

  theorem Html401RowF.usedClasses_mapRefs {C₁ W₁ C₂ W₂ : Type}
      (fc : C₁ → C₂) (fw : W₁ → W₂) :
      ∀ (r : Html401RowF C₁ W₁), (r.mapRefs fc fw).usedClasses = r.usedClasses.map fc
    | .mk cells => Html401CellF.usedClassesList_mapRefs fc fw cells

  theorem Html401RowF.usedClassesList_mapRefs {C₁ W₁ C₂ W₂ : Type}
      (fc : C₁ → C₂) (fw : W₁ → W₂) :
      ∀ (rs : List (Html401RowF C₁ W₁)),
        Html401RowF.usedClassesList (Html401RowF.mapRefsList fc fw rs) =
          (Html401RowF.usedClassesList rs).map fc
    | [] => rfl
    | r :: rs => by
      simp only [Html401RowF.mapRefsList, Html401RowF.usedClassesList, List.map_append]
      rw [Html401RowF.usedClasses_mapRefs, Html401RowF.usedClassesList_mapRefs]

  theorem Html401CellF.usedClasses_mapRefs {C₁ W₁ C₂ W₂ : Type}
      (fc : C₁ → C₂) (fw : W₁ → W₂) :
      ∀ (c : Html401CellF C₁ W₁), (c.mapRefs fc fw).usedClasses = c.usedClasses.map fc
    | .mk _ _ _ _ _ _ _ body => by
      simp only [Html401CellF.mapRefs, Html401CellF.usedClasses, List.map_cons]
      rw [Html401NodeF.usedClassesList_mapRefs]

  theorem Html401CellF.usedClassesList_mapRefs {C₁ W₁ C₂ W₂ : Type}
      (fc : C₁ → C₂) (fw : W₁ → W₂) :
      ∀ (cs : List (Html401CellF C₁ W₁)),
        Html401CellF.usedClassesList (Html401CellF.mapRefsList fc fw cs) =
          (Html401CellF.usedClassesList cs).map fc
    | [] => rfl
    | c :: cs => by
      simp only [Html401CellF.mapRefsList, Html401CellF.usedClassesList, List.map_append]
      rw [Html401CellF.usedClasses_mapRefs, Html401CellF.usedClassesList_mapRefs]
end

/-! ### Complete URL Surface (`link`, `form`, `actionButton`, `img`) & Intrinsic Safety -/

mutual
  def Html401NodeF.allUrls {C W : Type} : Html401NodeF C W → List String
    | .text _ => []
    | .br => []
    | .hr _ => []
    | .container _ _ _ cs => Html401NodeF.allUrlsList cs
    | .link href _ _ cs => href :: Html401NodeF.allUrlsList cs
    | .form act _ _ _ cs => act :: Html401NodeF.allUrlsList cs
    | .button _ _ _ cs => Html401NodeF.allUrlsList cs
    | .actionButton href _ _ cs => href :: Html401NodeF.allUrlsList cs
    | .img src _ _ _ _ _ => [src]
    | .input _ _ _ _ _ _ => []
    | .table _ _ _ _ _ _ _ rows => Html401RowF.allUrlsList rows
    | .disclosureTrigger _ _ _ lbl => Html401NodeF.allUrlsList lbl
    | .disclosurePanel _ _ cs => Html401NodeF.allUrlsList cs
    | .tabTrigger _ _ _ _ _ lbl => Html401NodeF.allUrlsList lbl
    | .tabPanel _ _ _ cs => Html401NodeF.allUrlsList cs

  def Html401NodeF.allUrlsList {C W : Type} : List (Html401NodeF C W) → List String
    | [] => []
    | n :: ns => n.allUrls ++ Html401NodeF.allUrlsList ns

  def Html401RowF.allUrls {C W : Type} : Html401RowF C W → List String
    | .mk cells => Html401CellF.allUrlsList cells

  def Html401RowF.allUrlsList {C W : Type} : List (Html401RowF C W) → List String
    | [] => []
    | r :: rs => r.allUrls ++ Html401RowF.allUrlsList rs

  def Html401CellF.allUrls {C W : Type} : Html401CellF C W → List String
    | .mk _ _ _ _ _ _ _ body => Html401NodeF.allUrlsList body

  def Html401CellF.allUrlsList {C W : Type} : List (Html401CellF C W) → List String
    | [] => []
    | c :: cs => c.allUrls ++ Html401CellF.allUrlsList cs
end

def Html401Doc.allUrls (doc : Html401Doc) : List String :=
  Html401NodeF.allUrlsList doc.body

mutual
  theorem Html401NodeF.allUrls_safe {C W : Type} :
      ∀ (n : Html401NodeF C W) (u : String), u ∈ n.allUrls → sanitizeUrl u = some u
    | .text _, _, h => nomatch h
    | .br, _, h => nomatch h
    | .hr _, _, h => nomatch h
    | .container _ _ _ cs, u, h => Html401NodeF.allUrlsList_safe cs u h
    | .link href hSafe _ cs, u, h => by
      simp only [Html401NodeF.allUrls, List.mem_cons] at h
      cases h with
      | inl heq => subst heq; exact hSafe
      | inr htail => exact Html401NodeF.allUrlsList_safe cs u htail
    | .form act hSafe _ _ cs, u, h => by
      simp only [Html401NodeF.allUrls, List.mem_cons] at h
      cases h with
      | inl heq => subst heq; exact hSafe
      | inr htail => exact Html401NodeF.allUrlsList_safe cs u htail
    | .button _ _ _ cs, u, h => Html401NodeF.allUrlsList_safe cs u h
    | .actionButton href hSafe _ cs, u, h => by
      simp only [Html401NodeF.allUrls, List.mem_cons] at h
      cases h with
      | inl heq => subst heq; exact hSafe
      | inr htail => exact Html401NodeF.allUrlsList_safe cs u htail
    | .img src hSafe _ _ _ _, u, h => by
      simp only [Html401NodeF.allUrls, List.mem_cons, List.not_mem_nil, or_false] at h
      subst h; exact hSafe
    | .input _ _ _ _ _ _, _, h => nomatch h
    | .table _ _ _ _ _ _ _ rows, u, h => Html401RowF.allUrlsList_safe rows u h
    | .disclosureTrigger _ _ _ lbl, u, h => Html401NodeF.allUrlsList_safe lbl u h
    | .disclosurePanel _ _ cs, u, h => Html401NodeF.allUrlsList_safe cs u h
    | .tabTrigger _ _ _ _ _ lbl, u, h => Html401NodeF.allUrlsList_safe lbl u h
    | .tabPanel _ _ _ cs, u, h => Html401NodeF.allUrlsList_safe cs u h

  theorem Html401NodeF.allUrlsList_safe {C W : Type} :
      ∀ (ns : List (Html401NodeF C W)) (u : String),
        u ∈ Html401NodeF.allUrlsList ns → sanitizeUrl u = some u
    | [], _, h => nomatch h
    | n :: ns, u, h => by
      simp only [Html401NodeF.allUrlsList, List.mem_append] at h
      cases h with
      | inl h1 => exact Html401NodeF.allUrls_safe n u h1
      | inr h2 => exact Html401NodeF.allUrlsList_safe ns u h2

  theorem Html401RowF.allUrls_safe {C W : Type} :
      ∀ (r : Html401RowF C W) (u : String), u ∈ r.allUrls → sanitizeUrl u = some u
    | .mk cells, u, h => Html401CellF.allUrlsList_safe cells u h

  theorem Html401RowF.allUrlsList_safe {C W : Type} :
      ∀ (rs : List (Html401RowF C W)) (u : String),
        u ∈ Html401RowF.allUrlsList rs → sanitizeUrl u = some u
    | [], _, h => nomatch h
    | r :: rs, u, h => by
      simp only [Html401RowF.allUrlsList, List.mem_append] at h
      cases h with
      | inl h1 => exact Html401RowF.allUrls_safe r u h1
      | inr h2 => exact Html401RowF.allUrlsList_safe rs u h2

  theorem Html401CellF.allUrls_safe {C W : Type} :
      ∀ (c : Html401CellF C W) (u : String), u ∈ c.allUrls → sanitizeUrl u = some u
    | .mk _ _ _ _ _ _ _ body, u, h => Html401NodeF.allUrlsList_safe body u h

  theorem Html401CellF.allUrlsList_safe {C W : Type} :
      ∀ (cs : List (Html401CellF C W)) (u : String),
        u ∈ Html401CellF.allUrlsList cs → sanitizeUrl u = some u
    | [], _, h => nomatch h
    | c :: cs, u, h => by
      simp only [Html401CellF.allUrlsList, List.mem_append] at h
      cases h with
      | inl h1 => exact Html401CellF.allUrls_safe c u h1
      | inr h2 => exact Html401CellF.allUrlsList_safe cs u h2
end

/-! ### Full-AST Viewport Width Bound Invariant -/

/-- Sum of explicit pixel widths (`widthPx`) across all cells in a table row. -/
def Html401CellF.explicitWidthSum {C W : Type} : List (Html401CellF C W) → Nat
  | [] => 0
  | .mk _ _ wp _ _ _ _ _ :: rest => wp.getD 0 + Html401CellF.explicitWidthSum rest

theorem Html401CellF.explicitWidthSum_resolve {C W C' W' : Type}
    (poolC : List C) (poolW : List W)
    (fc : (c : C) → c ∈ poolC → C') (fw : (w : W) → w ∈ poolW → W') :
    ∀ (cs : List (Html401CellF C W)) hc hw,
      Html401CellF.explicitWidthSum (Html401CellF.resolveList poolC poolW fc fw cs hc hw) =
        Html401CellF.explicitWidthSum cs
  | [], _, _ => rfl
  | .mk _ _ _ _ _ _ _ _ :: rest, hc, hw => by
    simp only [Html401CellF.resolveList, Html401CellF.resolve, Html401CellF.explicitWidthSum]
    rw [Html401CellF.explicitWidthSum_resolve poolC poolW fc fw rest]

mutual
  /--
  Structural viewport width bound invariant across the entire HTML 4.01 AST:
  every `<table>`, `<img>`, `<td>`, and row explicit-width sum is bounded by `maxW`.
  -/
  def Html401NodeF.allWidthsBounded {C W : Type} (maxW : Nat) : Html401NodeF C W → Prop
    | .text _ => True
    | .br => True
    | .hr _ => True
    | .container _ _ _ cs => Html401NodeF.allWidthsBoundedList maxW cs
    | .link _ _ _ cs => Html401NodeF.allWidthsBoundedList maxW cs
    | .form _ _ _ _ cs => Html401NodeF.allWidthsBoundedList maxW cs
    | .button _ _ _ cs => Html401NodeF.allWidthsBoundedList maxW cs
    | .actionButton _ _ _ cs => Html401NodeF.allWidthsBoundedList maxW cs
    | .img _ _ _ w _ _ => ∀ pw, w = some pw → pw ≤ maxW
    | .input _ _ _ _ _ _ => True
    | .table _ _ _ _ _ _ wpx rows =>
      (∀ w, wpx = some w → w ≤ maxW) ∧ Html401RowF.allWidthsBoundedList maxW rows
    | .disclosureTrigger _ _ _ lbl => Html401NodeF.allWidthsBoundedList maxW lbl
    | .disclosurePanel _ _ cs => Html401NodeF.allWidthsBoundedList maxW cs
    | .tabTrigger _ _ _ _ _ lbl => Html401NodeF.allWidthsBoundedList maxW lbl
    | .tabPanel _ _ _ cs => Html401NodeF.allWidthsBoundedList maxW cs

  def Html401NodeF.allWidthsBoundedList {C W : Type} (maxW : Nat) : List (Html401NodeF C W) → Prop
    | [] => True
    | n :: ns => n.allWidthsBounded maxW ∧ Html401NodeF.allWidthsBoundedList maxW ns

  def Html401RowF.allWidthsBounded {C W : Type} (maxW : Nat) : Html401RowF C W → Prop
    | .mk cells =>
      Html401CellF.explicitWidthSum cells ≤ maxW ∧ Html401CellF.allWidthsBoundedList maxW cells

  def Html401RowF.allWidthsBoundedList {C W : Type} (maxW : Nat) : List (Html401RowF C W) → Prop
    | [] => True
    | r :: rs => r.allWidthsBounded maxW ∧ Html401RowF.allWidthsBoundedList maxW rs

  def Html401CellF.allWidthsBounded {C W : Type} (maxW : Nat) : Html401CellF C W → Prop
    | .mk _ _ wp _ _ _ _ body =>
      (∀ w, wp = some w → w ≤ maxW) ∧ Html401NodeF.allWidthsBoundedList maxW body

  def Html401CellF.allWidthsBoundedList {C W : Type} (maxW : Nat) : List (Html401CellF C W) → Prop
    | [] => True
    | c :: cs => c.allWidthsBounded maxW ∧ Html401CellF.allWidthsBoundedList maxW cs
end

mutual
  theorem Html401NodeF.allWidthsBounded_resolve {C W C' W' : Type} (maxW : Nat)
      (poolC : List C) (poolW : List W)
      (fc : (c : C) → c ∈ poolC → C') (fw : (w : W) → w ∈ poolW → W') :
      ∀ (n : Html401NodeF C W) hc hw,
        n.allWidthsBounded maxW →
        (n.resolve poolC poolW fc fw hc hw).allWidthsBounded maxW
    | .text _, _, _, _ => trivial
    | .br, _, _, _ => trivial
    | .hr _, _, _, _ => trivial
    | .container _ _ _ cs, _, hw, h =>
      Html401NodeF.allWidthsBoundedList_resolve maxW poolC poolW fc fw cs _ hw h
    | .link _ _ _ cs, _, hw, h =>
      Html401NodeF.allWidthsBoundedList_resolve maxW poolC poolW fc fw cs _ hw h
    | .form _ _ _ _ cs, _, hw, h =>
      Html401NodeF.allWidthsBoundedList_resolve maxW poolC poolW fc fw cs _ hw h
    | .button _ _ _ cs, _, hw, h =>
      Html401NodeF.allWidthsBoundedList_resolve maxW poolC poolW fc fw cs _ hw h
    | .actionButton _ _ _ cs, _, hw, h =>
      Html401NodeF.allWidthsBoundedList_resolve maxW poolC poolW fc fw cs _ hw h
    | .img _ _ _ _ _ _, _, _, h => h
    | .input _ _ _ _ _ _, _, _, _ => trivial
    | .table _ _ _ _ _ _ _ rows, _, hw, ⟨hwpx, hrows⟩ =>
      ⟨hwpx, Html401RowF.allWidthsBoundedList_resolve maxW poolC poolW fc fw rows _ hw hrows⟩
    | .disclosureTrigger _ _ _ lbl, _, _, h =>
      Html401NodeF.allWidthsBoundedList_resolve maxW poolC poolW fc fw lbl _ _ h
    | .disclosurePanel _ _ cs, _, _, h =>
      Html401NodeF.allWidthsBoundedList_resolve maxW poolC poolW fc fw cs _ _ h
    | .tabTrigger _ _ _ _ _ lbl, _, _, h =>
      Html401NodeF.allWidthsBoundedList_resolve maxW poolC poolW fc fw lbl _ _ h
    | .tabPanel _ _ _ cs, _, _, h =>
      Html401NodeF.allWidthsBoundedList_resolve maxW poolC poolW fc fw cs _ _ h

  theorem Html401NodeF.allWidthsBoundedList_resolve {C W C' W' : Type} (maxW : Nat)
      (poolC : List C) (poolW : List W)
      (fc : (c : C) → c ∈ poolC → C') (fw : (w : W) → w ∈ poolW → W') :
      ∀ (ns : List (Html401NodeF C W)) hc hw,
        Html401NodeF.allWidthsBoundedList maxW ns →
        Html401NodeF.allWidthsBoundedList maxW (Html401NodeF.resolveList poolC poolW fc fw ns hc hw)
    | [], _, _, _ => trivial
    | n :: ns, _, _, ⟨hn, hns⟩ =>
      ⟨ Html401NodeF.allWidthsBounded_resolve maxW poolC poolW fc fw n _ _ hn
      , Html401NodeF.allWidthsBoundedList_resolve maxW poolC poolW fc fw ns _ _ hns ⟩

  theorem Html401RowF.allWidthsBounded_resolve {C W C' W' : Type} (maxW : Nat)
      (poolC : List C) (poolW : List W)
      (fc : (c : C) → c ∈ poolC → C') (fw : (w : W) → w ∈ poolW → W') :
      ∀ (r : Html401RowF C W) hc hw,
        r.allWidthsBounded maxW →
        (r.resolve poolC poolW fc fw hc hw).allWidthsBounded maxW
    | .mk cells, hc, hw, ⟨hsum, hcells⟩ => by
      refine ⟨?_, Html401CellF.allWidthsBoundedList_resolve maxW poolC poolW fc fw cells hc hw hcells⟩
      rw [Html401CellF.explicitWidthSum_resolve]
      exact hsum

  theorem Html401RowF.allWidthsBoundedList_resolve {C W C' W' : Type} (maxW : Nat)
      (poolC : List C) (poolW : List W)
      (fc : (c : C) → c ∈ poolC → C') (fw : (w : W) → w ∈ poolW → W') :
      ∀ (rs : List (Html401RowF C W)) hc hw,
        Html401RowF.allWidthsBoundedList maxW rs →
        Html401RowF.allWidthsBoundedList maxW (Html401RowF.resolveList poolC poolW fc fw rs hc hw)
    | [], _, _, _ => trivial
    | r :: rs, _, _, ⟨hr, hrs⟩ =>
      ⟨ Html401RowF.allWidthsBounded_resolve maxW poolC poolW fc fw r _ _ hr
      , Html401RowF.allWidthsBoundedList_resolve maxW poolC poolW fc fw rs _ _ hrs ⟩

  theorem Html401CellF.allWidthsBounded_resolve {C W C' W' : Type} (maxW : Nat)
      (poolC : List C) (poolW : List W)
      (fc : (c : C) → c ∈ poolC → C') (fw : (w : W) → w ∈ poolW → W') :
      ∀ (c : Html401CellF C W) hc hw,
        c.allWidthsBounded maxW →
        (c.resolve poolC poolW fc fw hc hw).allWidthsBounded maxW
    | .mk _ _ _ _ _ _ _ body, _, hw, ⟨hwp, hbody⟩ =>
      ⟨hwp, Html401NodeF.allWidthsBoundedList_resolve maxW poolC poolW fc fw body _ hw hbody⟩

  theorem Html401CellF.allWidthsBoundedList_resolve {C W C' W' : Type} (maxW : Nat)
      (poolC : List C) (poolW : List W)
      (fc : (c : C) → c ∈ poolC → C') (fw : (w : W) → w ∈ poolW → W') :
      ∀ (cs : List (Html401CellF C W)) hc hw,
        Html401CellF.allWidthsBoundedList maxW cs →
        Html401CellF.allWidthsBoundedList maxW (Html401CellF.resolveList poolC poolW fc fw cs hc hw)
    | [], _, _, _ => trivial
    | c :: cs, _, _, ⟨hc1, hcs⟩ =>
      ⟨ Html401CellF.allWidthsBounded_resolve maxW poolC poolW fc fw c _ _ hc1
      , Html401CellF.allWidthsBoundedList_resolve maxW poolC poolW fc fw cs _ _ hcs ⟩
end

end Html2000
