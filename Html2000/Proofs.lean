import Html2000.Basic
import Html2000.ModernIR
import Html2000.MicroJS
import Html2000.Html401
import Html2000.Compile

namespace Html2000

/-! ## 1. Color Compositing & Typography Soundness -/

theorem blendChannel_opaque (fg bg : Nat) :
    blendChannel fg 255 bg = clampByte fg := by
  unfold blendChannel clampByte
  have hmin : min 255 255 = 255 := Nat.min_self 255
  rw [hmin]
  omega

/-- Theorem 1: Opaque alpha (`a = 255`) yields the exact foreground RGB color. -/
theorem alphaBlend_opaque (r g b : Nat) (hr : r ≤ 255) (hg : g ≤ 255) (hb : b ≤ 255) (bg : RGB) :
    alphaBlend ⟨r, g, b, 255⟩ bg = ⟨r, g, b⟩ := by
  unfold alphaBlend
  simp only [blendChannel_opaque, clampByte_of_le hr, clampByte_of_le hg, clampByte_of_le hb]

theorem blendChannel_transparent (fg bg : Nat) :
    blendChannel fg 0 bg = clampByte bg := by
  unfold blendChannel clampByte
  have hmin : min 0 255 = 0 := Nat.min_eq_left (Nat.zero_le 255)
  rw [hmin]
  omega

/-- Theorem 2: Transparent alpha (`a = 0`) yields the exact background RGB color. -/
theorem alphaBlend_transparent (r g b : Nat) (bg : RGB)
    (hr : bg.r ≤ 255) (hg : bg.g ≤ 255) (hb : bg.b ≤ 255) :
    alphaBlend ⟨r, g, b, 0⟩ bg = bg := by
  cases bg with
  | mk br bg' bb =>
    unfold alphaBlend
    simp only [blendChannel_transparent, clampByte_of_le hr, clampByte_of_le hg, clampByte_of_le hb]

/-- Theorem 3: Blended channel always lies in `[min fg' bg', max fg' bg']`. -/
theorem alphaBlend_channel_bounds (fg a bg : Nat) :
    min (clampByte fg) (clampByte bg) ≤ blendChannel fg a bg ∧
    blendChannel fg a bg ≤ max (clampByte fg) (clampByte bg) := by
  unfold blendChannel clampByte
  let a' := min a 255
  let f := min fg 255
  let b := min bg 255
  have ha' : a' ≤ 255 := Nat.min_le_right a 255
  have hml1 : a' * min f b ≤ a' * f := Nat.mul_le_mul_left a' (Nat.min_le_left f b)
  have hml2 : (255 - a') * min f b ≤ (255 - a') * b :=
    Nat.mul_le_mul_left (255 - a') (Nat.min_le_right f b)
  have hmu1 : a' * f ≤ a' * max f b := Nat.mul_le_mul_left a' (Nat.le_max_left f b)
  have hmu2 : (255 - a') * b ≤ (255 - a') * max f b :=
    Nat.mul_le_mul_left (255 - a') (Nat.le_max_right f b)
  have hsum_min : a' * min f b + (255 - a') * min f b = 255 * min f b := by
    rw [← Nat.add_mul, Nat.add_sub_of_le ha']
  have hsum_max : a' * max f b + (255 - a') * max f b = 255 * max f b := by
    rw [← Nat.add_mul, Nat.add_sub_of_le ha']
  have hlo : 255 * min f b ≤ a' * f + (255 - a') * b := by omega
  have hhi : a' * f + (255 - a') * b ≤ 255 * max f b := by omega
  change min f b ≤ (a' * f + (255 - a') * b + 127) / 255 ∧
         (a' * f + (255 - a') * b + 127) / 255 ≤ max f b
  omega

/-- Theorem 3b: The CSS1 contrast guard always guarantees at least 35,000 (~14%) luminance separation. -/
theorem ensureContrast_readable (fg bg : RGB) :
    lumaDiff (ensureReadableContrast fg bg) bg ≥ 35000 :=
  ensureReadableContrast_ge fg bg

/-- Theorem 4: Font size clamping into `[8, 120]` is monotonic. -/
theorem clampFontSize_mono {a b : Nat} (h : a ≤ b) :
    (clampFontSize a).val ≤ (clampFontSize b).val := by
  simp only [clampFontSize]
  omega

/-! ## 2. IE 5.0 vs W3C Box-Model Independence, Exact Splitting & Centering Equivalence -/

/-- Theorem 5: Every `BoxStyle` has identical outer width under W3C and IE 5.0 Quirks Mode. -/
theorem box_model_outer_equiv (b : BoxStyle) (avail : Nat) :
    BoxStyle.outerWidthW3C b avail = BoxStyle.outerWidthIE5 b avail := by
  cases b with
  | sized w h m =>
    cases w <;> simp [BoxStyle.outerWidthW3C, BoxStyle.outerWidthIE5]
  | framed p bd bdc m =>
    rfl

/-- Theorem 6: Every `BoxStyle` has identical content width under W3C and IE 5.0 Quirks Mode. -/
theorem box_model_content_equiv (b : BoxStyle) (avail : Nat) :
    BoxStyle.contentWidthW3C b avail = BoxStyle.contentWidthIE5 b avail := by
  cases b with
  | sized w h m =>
    cases w <;> simp [BoxStyle.contentWidthW3C, BoxStyle.contentWidthIE5]
  | framed p bd bdc m =>
    rfl

/--
Theorem 7a: Splitting a modern `border-box` element into `(outer, inner)` via `splitModernBox`
reproduces the exact modern outer width and inner content width identically on both W3C and IE 5.0.
-/
theorem splitModernBox_exact_borderBox (w avail : Nat) (h : Option Nat)
    (pad bdr : Edges) (bdrColors : BorderColors) (mrg : Edges) :
    let (outer, inner) := BoxStyle.splitModernBox .borderBox w h pad bdr bdrColors mrg
    BoxStyle.outerWidthW3C outer avail = BoxStyle.modernOuterWidth .borderBox w pad bdr ∧
    BoxStyle.outerWidthIE5 outer avail = BoxStyle.modernOuterWidth .borderBox w pad bdr ∧
    BoxStyle.contentWidthW3C inner (BoxStyle.contentWidthW3C outer avail) =
      BoxStyle.modernContentWidth .borderBox w pad bdr ∧
    BoxStyle.contentWidthIE5 inner (BoxStyle.contentWidthIE5 outer avail) =
      BoxStyle.modernContentWidth .borderBox w pad bdr := by
  simp [BoxStyle.splitModernBox, BoxStyle.modernOuterWidth, BoxStyle.modernContentWidth,
        BoxStyle.outerWidthW3C, BoxStyle.outerWidthIE5,
        BoxStyle.contentWidthW3C, BoxStyle.contentWidthIE5, Edges.zero, Edges.horiz]

/--
Theorem 7b: Splitting a modern `content-box` element into `(outer, inner)` via `splitModernBox`
reproduces the exact modern outer width and inner content width identically on both W3C and IE 5.0.
-/
theorem splitModernBox_exact_contentBox (w avail : Nat) (h : Option Nat)
    (pad bdr : Edges) (bdrColors : BorderColors) (mrg : Edges) :
    let (outer, inner) := BoxStyle.splitModernBox .contentBox w h pad bdr bdrColors mrg
    BoxStyle.outerWidthW3C outer avail = BoxStyle.modernOuterWidth .contentBox w pad bdr ∧
    BoxStyle.outerWidthIE5 outer avail = BoxStyle.modernOuterWidth .contentBox w pad bdr ∧
    BoxStyle.contentWidthW3C inner (BoxStyle.contentWidthW3C outer avail) =
      BoxStyle.modernContentWidth .contentBox w pad bdr ∧
    BoxStyle.contentWidthIE5 inner (BoxStyle.contentWidthIE5 outer avail) =
      BoxStyle.modernContentWidth .contentBox w pad bdr := by
  dsimp only [BoxStyle.splitModernBox, BoxStyle.modernOuterWidth, BoxStyle.modernContentWidth,
              BoxStyle.outerWidthW3C, BoxStyle.outerWidthIE5,
              BoxStyle.contentWidthW3C, BoxStyle.contentWidthIE5, Edges.zero, Edges.horiz]
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Theorem 8a: Every CSS1 rule emitted by `compile doc` is box-model independent across W3C & IE5. -/
theorem compile_all_boxes_equiv (doc : ModernDoc) (avail : Nat) :
    ∀ st ∈ (compile doc).sheet.toList,
      BoxStyle.outerWidthW3C st.box avail = BoxStyle.outerWidthIE5 st.box avail ∧
      BoxStyle.contentWidthW3C st.box avail = BoxStyle.contentWidthIE5 st.box avail := by
  intro st _
  exact ⟨box_model_outer_equiv st.box avail, box_model_content_equiv st.box avail⟩

/-- Theorem 8b: HTML 4.01 `<table align="center">` yields identical centering offsets on W3C and IE 5.0. -/
theorem centering_ie5_w3c_equiv (alignCenter : Bool) (w avail : Nat) :
    centerOffsetW3C alignCenter w avail = centerOffsetIE5 alignCenter w avail := rfl

/-! ## 3. Uniform Grid Chunking -/

private theorem padRow_length {α : Type} (cols : Nat) (emptyCell : α) (row : List α)
    (hle : row.length ≤ cols) : (padRow cols emptyCell row).length = cols := by
  unfold padRow
  simp only [List.length_append, List.length_replicate]
  omega

private theorem chunkGridAux_rows_balanced {α : Type} (cols : Nat) (h : cols ≥ 1)
    (emptyCell : α) :
    ∀ (cells : List α) (row : List α),
      row ∈ chunkGridAux cols h emptyCell cells → row.length = cols
  | [], _, hm => by
    unfold chunkGridAux at hm
    exact nomatch hm
  | x :: xs, row, hm => by
    unfold chunkGridAux at hm
    simp only [List.mem_cons] at hm
    cases hm with
    | inl heq =>
      subst heq
      apply padRow_length
      simp only [List.length_take]
      exact Nat.min_le_left cols (x :: xs).length
    | inr htail =>
      exact chunkGridAux_rows_balanced cols h emptyCell ((x :: xs).drop cols) row htail
termination_by cells => cells.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- Theorem 12: Every row produced by `chunkGrid` has exact uniform width `cols`. -/
theorem chunkGrid_rows_balanced {α : Type} (cols : Nat) (h : cols ≥ 1)
    (emptyCell : α) (cells : List α) (row : List α)
    (hm : row ∈ chunkGrid cols emptyCell cells) :
    row.length = cols := by
  unfold chunkGrid at hm
  simp only [h, ↓reduceDIte] at hm
  exact chunkGridAux_rows_balanced cols h emptyCell cells row hm

/-! ## 4. Exact Visible-Text Preservation -/

private theorem visibleTextsList_wrapSplit (outerOpt : Option Style2000)
    (nodes : List PreHtml401Node) :
    Html401NodeF.visibleTextsList (wrapSplit outerOpt nodes) =
      Html401NodeF.visibleTextsList nodes := by
  cases outerOpt <;> simp [wrapSplit, Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts]

private theorem visibleTextsList_wrapFloatOrCenter (ms : ModernStyle) (wrapSt : Style2000)
    (nodes : List PreHtml401Node) :
    Html401NodeF.visibleTextsList (wrapFloatOrCenter ms wrapSt nodes) =
      Html401NodeF.visibleTextsList nodes := by
  unfold wrapFloatOrCenter
  cases ms.floatSide with
  | none =>
    dsimp only
    split <;> simp [Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts,
                    Html401RowF.visibleTextsList, Html401RowF.visibleTexts,
                    Html401CellF.visibleTextsList, Html401CellF.visibleTexts]
  | some al =>
    cases al with
    | left =>
      simp [Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts,
            Html401RowF.visibleTextsList, Html401RowF.visibleTexts,
            Html401CellF.visibleTextsList, Html401CellF.visibleTexts]
    | right =>
      simp [Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts,
            Html401RowF.visibleTextsList, Html401RowF.visibleTexts,
            Html401CellF.visibleTextsList, Html401CellF.visibleTexts]
    | center =>
      dsimp only
      split <;> simp [Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts,
                      Html401RowF.visibleTextsList, Html401RowF.visibleTexts,
                      Html401CellF.visibleTextsList, Html401CellF.visibleTexts]

private theorem visibleTextsList_wrapBox (ms : ModernStyle) (wrapSt : Style2000)
    (outerOpt : Option Style2000) (nodes : List PreHtml401Node) :
    Html401NodeF.visibleTextsList (wrapBox ms wrapSt outerOpt nodes) =
      Html401NodeF.visibleTextsList nodes := by
  unfold wrapBox
  rw [visibleTextsList_wrapFloatOrCenter, visibleTextsList_wrapSplit]

private theorem visibleTexts_setCellHAlign {C W : Type} (ha : Option HAlign) (c : Html401CellF C W) :
    (setCellHAlign ha c).visibleTexts = c.visibleTexts := by
  cases c; rfl

private theorem visibleTextsList_setLastCellHAlign {C W : Type} (ha : Option HAlign) :
    ∀ (cs : List (Html401CellF C W)),
      Html401CellF.visibleTextsList (setLastCellHAlign ha cs) = Html401CellF.visibleTextsList cs
  | [] => rfl
  | [c] => by simp [setLastCellHAlign, Html401CellF.visibleTextsList, visibleTexts_setCellHAlign]
  | c1 :: c2 :: rest => by
    simp only [setLastCellHAlign, Html401CellF.visibleTextsList]
    rw [visibleTextsList_setLastCellHAlign ha (c2 :: rest)]
    rfl

private theorem visibleTextsList_applySpaceBetween {C W : Type}
    (spacer : Html401CellF C W) (hsp : spacer.visibleTexts = [])
    (cs : List (Html401CellF C W)) :
    Html401CellF.visibleTextsList (applySpaceBetween spacer cs) = Html401CellF.visibleTextsList cs := by
  cases cs with
  | nil => rfl
  | cons c1 rest =>
    cases rest with
    | nil => rfl
    | cons c2 tl =>
      cases tl with
      | nil =>
        cases c1; cases c2
        simp only [applySpaceBetween]
        split <;> simp [Html401CellF.visibleTextsList, Html401CellF.visibleTexts, hsp]
      | cons c3 tl2 =>
        simp only [applySpaceBetween, Html401CellF.visibleTextsList,
                   visibleTexts_setCellHAlign, visibleTextsList_setLastCellHAlign]

private theorem visibleTextsList_replicate_empty {C W : Type} (n : Nat)
    (col : { k : Nat // k ≥ 1 }) (cls : C) (wp wpct : Option Nat)
    (ha : Option HAlign) (va : VAlign) (nw : Bool) :
    Html401CellF.visibleTextsList
      (List.replicate n (Html401CellF.mk col cls wp wpct ha va nw ([] : List (Html401NodeF C W)))) = [] := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [List.replicate, Html401CellF.visibleTextsList, Html401CellF.visibleTexts,
          Html401NodeF.visibleTextsList, ih]

private theorem visibleTextsList_chunkGridAux {C W : Type} (cols : Nat) (h : cols ≥ 1)
    (col : { k : Nat // k ≥ 1 }) (cls : C) (wp wpct : Option Nat)
    (ha : Option HAlign) (va : VAlign) (nw : Bool) :
    ∀ (cells : List (Html401CellF C W)),
      Html401RowF.visibleTextsList
        ((chunkGridAux cols h (Html401CellF.mk col cls wp wpct ha va nw []) cells).map Html401RowF.mk) =
      Html401CellF.visibleTextsList cells
  | [] => by simp [chunkGridAux, Html401RowF.visibleTextsList, Html401CellF.visibleTextsList]
  | x :: xs => by
    unfold chunkGridAux
    simp only [List.map_cons, Html401RowF.visibleTextsList, Html401RowF.visibleTexts]
    rw [visibleTextsList_chunkGridAux cols h col cls wp wpct ha va nw ((x :: xs).drop cols)]
    unfold padRow
    rw [Html401CellF.visibleTextsList_append, visibleTextsList_replicate_empty, List.append_nil,
        ← Html401CellF.visibleTextsList_append, List.take_append_drop]
termination_by cells => cells.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

private theorem visibleTextsList_chunkGrid {C W : Type} (cols : Nat) (h : cols ≥ 1)
    (col : { k : Nat // k ≥ 1 }) (cls : C) (wp wpct : Option Nat)
    (ha : Option HAlign) (va : VAlign) (nw : Bool)
    (cells : List (Html401CellF C W)) :
    Html401RowF.visibleTextsList
      ((chunkGrid cols (Html401CellF.mk col cls wp wpct ha va nw []) cells).map Html401RowF.mk) =
    Html401CellF.visibleTextsList cells := by
  unfold chunkGrid
  simp only [h, ↓reduceDIte]
  exact visibleTextsList_chunkGridAux cols h col cls wp wpct ha va nw cells

private theorem visibleTextsList_insertGapBetween
    (gapNode : PreHtml401Node) (hgap : gapNode.visibleTexts = [])
    (chunks : List (List PreHtml401Node)) :
    Html401NodeF.visibleTextsList (insertGapBetween gapNode chunks) =
      (chunks.map Html401NodeF.visibleTextsList).flatten := by
  induction chunks with
  | nil => rfl
  | cons xs rest ih =>
    cases rest with
    | nil => simp [insertGapBetween]
    | cons ys tl =>
      simp only [insertGapBetween, Html401NodeF.visibleTextsList_append,
                 Html401NodeF.visibleTextsList, hgap, List.nil_append, List.map_cons, List.flatten_cons]
      rw [ih]
      simp [List.map_cons, List.flatten_cons]

mutual
  private theorem lowerNode_visibleTexts (bg : RGB) (nextId : Nat) :
      ∀ (n : ModernNode),
        Html401NodeF.visibleTextsList (lowerNode bg nextId n).1 = n.visibleTexts
    | .text val => rfl
    | .elem d children => by
      unfold lowerNode ModernNode.visibleTexts
      cases hdrop : isDroppedElement d with
      | true => simp [Html401NodeF.visibleTextsList]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hA : (toLowerAscii d.tag == "a") = true
        · simp only [hA, Bool.false_eq_true, ↓reduceIte]
          cases hhref : d.href with
          | none =>
            dsimp only
            rw [visibleTextsList_wrapBox]
            simp only [Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, List.append_nil]
            exact lowerNodes_visibleTexts _ nextId children
          | some rawHref =>
            dsimp only
            split
            · rw [visibleTextsList_wrapBox]
              simp only [Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, List.append_nil]
              exact lowerNodes_visibleTexts _ nextId children
            · rw [visibleTextsList_wrapBox]
              simp only [Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, List.append_nil]
              exact lowerNodes_visibleTexts _ nextId children
        · simp only [hA, Bool.false_eq_true, ↓reduceIte]
          by_cases hForm : (toLowerAscii d.tag == "form") = true
          · simp only [hForm, ↓reduceIte]
            have hfkids :
                Html401NodeF.visibleTextsList
                  (if (d.style.display == .flexRow) = true then
                    ([Html401NodeF.table
                        { (lowerStyle d.style bg false).2.2 with box := BoxStyle.default, bgColor := none, bgImage := none }
                        .none 0 0 0 none (effectiveWidthPx d.style)
                        (if (lowerLayoutCells (lowerStyle d.style bg false).1 (makeLayoutCellStyle (lowerStyle d.style bg false).2.2 0) d.style.vAlign none nextId children).1.isEmpty then []
                         else [.mk (lowerLayoutCells (lowerStyle d.style bg false).1 (makeLayoutCellStyle (lowerStyle d.style bg false).2.2 0) d.style.vAlign none nextId children).1])],
                     (lowerLayoutCells (lowerStyle d.style bg false).1 (makeLayoutCellStyle (lowerStyle d.style bg false).2.2 0) d.style.vAlign none nextId children).2)
                  else
                    lowerNodes (lowerStyle d.style bg false).1 nextId children).1 =
                ModernNode.visibleTextsList children := by
              split
              · have hraw := lowerLayoutCells_visibleTexts
                  (lowerStyle d.style bg false).1
                  (makeLayoutCellStyle (lowerStyle d.style bg false).2.2 0)
                  d.style.vAlign none nextId children
                cases hcs : (lowerLayoutCells (lowerStyle d.style bg false).1
                    (makeLayoutCellStyle (lowerStyle d.style bg false).2.2 0)
                    d.style.vAlign none nextId children).1 with
                | nil =>
                  rw [hcs] at hraw
                  simpa [Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, Html401RowF.visibleTextsList, Html401CellF.visibleTextsList] using hraw
                | cons c cs =>
                  rw [hcs] at hraw
                  simpa [Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, Html401RowF.visibleTextsList, Html401RowF.visibleTexts, List.append_nil] using hraw
              · exact lowerNodes_visibleTexts _ nextId children
            cases d.formAction with
            | none =>
              rw [visibleTextsList_wrapBox]
              simp only [Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, List.append_nil]
              exact hfkids
            | some rawAct =>
              dsimp only; split <;> (
                rw [visibleTextsList_wrapBox]
                simp only [Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, List.append_nil]
                exact hfkids)
          simp only [hForm, Bool.false_eq_true, ↓reduceIte]
          by_cases hBtn : (toLowerAscii d.tag == "button") = true
          · simp only [hBtn, ↓reduceIte]
            cases d.href with
            | none =>
              rw [visibleTextsList_wrapBox]
              simp only [Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, List.append_nil]
              exact lowerNodes_visibleTexts _ nextId children
            | some rawClick =>
              dsimp only; split <;> (
                rw [visibleTextsList_wrapBox]
                simp only [Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, List.append_nil]
                exact lowerNodes_visibleTexts _ nextId children)
          simp only [hBtn, Bool.false_eq_true, ↓reduceIte]
          by_cases hDet : (toLowerAscii d.tag == "details") = true
          · simp only [hDet, Bool.false_eq_true, ↓reduceIte]
            rw [visibleTextsList_wrapBox]
            simp only [Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, List.append_nil]
            exact lowerDetailsChildren_visibleTexts _ (nextId + 1) children
          · simp only [hDet, Bool.false_eq_true, ↓reduceIte]
            by_cases hTabs : (d.role == some "tabs" && decide (countTabsWidget children ≥ 2)) = true
            · rw [dif_pos hTabs]
              rw [visibleTextsList_wrapBox]
              simp only [Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, List.append_nil]
              exact lowerTabsPre_visibleTexts _ _ _ _ (nextId + 1) children
            · rw [dif_neg hTabs]
              by_cases hBr : (toLowerAscii d.tag == "br") = true
              · simp only [hBr, Bool.false_eq_true, ↓reduceIte]
                simp only [Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, List.nil_append]
                exact lowerNodes_visibleTexts _ nextId children
              · simp only [hBr, Bool.false_eq_true, ↓reduceIte]
                by_cases hHr : (toLowerAscii d.tag == "hr") = true
                · simp only [hHr, Bool.false_eq_true, ↓reduceIte]
                  rw [Html401NodeF.visibleTextsList_append, visibleTextsList_wrapBox]
                  simp only [Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, List.nil_append]
                  exact lowerNodes_visibleTexts _ nextId children
                · simp only [hHr, Bool.false_eq_true, ↓reduceIte]
                  by_cases hImg : (toLowerAscii d.tag == "img") = true
                  · simp only [hImg, Bool.false_eq_true, ↓reduceIte]
                    cases d.src with
                    | none => exact lowerNodes_visibleTexts _ nextId children
                    | some rawSrc =>
                      dsimp only
                      split
                      · rw [Html401NodeF.visibleTextsList_append, visibleTextsList_wrapBox]
                        simp only [Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, List.nil_append]
                        exact lowerNodes_visibleTexts _ nextId children
                      · exact lowerNodes_visibleTexts _ nextId children
                  · simp only [hImg, Bool.false_eq_true, ↓reduceIte]
                    by_cases hInp : (toLowerAscii d.tag == "input") = true
                    · simp only [hInp, Bool.false_eq_true, ↓reduceIte]
                      rw [Html401NodeF.visibleTextsList_append, visibleTextsList_wrapBox]
                      simp only [Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, List.nil_append]
                      exact lowerNodes_visibleTexts _ nextId children
                    · simp only [hInp, Bool.false_eq_true, ↓reduceIte]
                      by_cases hTbl : (toLowerAscii d.tag == "table" || d.style.display == .table) = true
                      · simp only [hTbl, Bool.false_eq_true, ↓reduceIte]
                        rw [visibleTextsList_wrapBox]
                        simp only [Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, List.append_nil]
                        exact lowerTableRows_visibleTexts _ _ nextId children
                      · simp only [hTbl, Bool.false_eq_true, ↓reduceIte]
                        by_cases hGrid : (d.style.display == .grid && decide (d.style.gridCols ≥ 2)) = true
                        · simp only [hGrid, Bool.false_eq_true, ↓reduceIte]
                          rw [visibleTextsList_wrapBox]
                          simp only [Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, List.append_nil]
                          have hge1 : d.style.gridCols ≥ 1 := by
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hGrid
                            omega
                          rw [visibleTextsList_chunkGrid d.style.gridCols hge1]
                          exact lowerLayoutCells_visibleTexts _ _ _ _ nextId children
                        · simp only [hGrid, Bool.false_eq_true, ↓reduceIte]
                          by_cases hFlex : (d.style.display == .flexRow) = true
                          · simp only [hFlex, Bool.false_eq_true, ↓reduceIte]
                            rw [visibleTextsList_wrapBox]
                            simp only [Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, List.append_nil]
                            let cellHAlign : Option HAlign :=
                              match d.style.justify with
                              | .center => some .center
                              | .end => some .right
                              | _ => none
                            have hraw := lowerLayoutCells_visibleTexts
                              (lowerStyle d.style bg false).1
                              (makeLayoutCellStyle (lowerStyle d.style bg false).2.2 d.style.gapPx)
                              d.style.vAlign cellHAlign nextId children
                            let spacerCell : PreHtml401Cell :=
                              .mk ⟨1, by omega⟩ (makeLayoutCellStyle (lowerStyle d.style bg false).2.2 d.style.gapPx)
                                none (some 100) none d.style.vAlign false []
                            let finalCells :=
                              if d.style.justify == .spaceBetween then
                                applySpaceBetween spacerCell
                                  (lowerLayoutCells
                                    (lowerStyle d.style bg false).1
                                    (makeLayoutCellStyle (lowerStyle d.style bg false).2.2 d.style.gapPx)
                                    d.style.vAlign cellHAlign nextId children).1
                              else
                                (lowerLayoutCells
                                  (lowerStyle d.style bg false).1
                                  (makeLayoutCellStyle (lowerStyle d.style bg false).2.2 d.style.gapPx)
                                  d.style.vAlign cellHAlign nextId children).1
                            have hfinal : Html401CellF.visibleTextsList finalCells =
                                ModernNode.visibleTextsList children := by
                              dsimp only [finalCells]
                              split
                              · rw [visibleTextsList_applySpaceBetween spacerCell rfl]; exact hraw
                              · exact hraw
                            change Html401RowF.visibleTextsList
                              (if finalCells.isEmpty then [] else [.mk finalCells]) =
                              ModernNode.visibleTextsList children
                            cases hcs : finalCells with
                            | nil =>
                              rw [hcs] at hfinal
                              simpa [Html401RowF.visibleTextsList, Html401CellF.visibleTextsList] using hfinal
                            | cons c cs =>
                              rw [hcs] at hfinal
                              simpa [Html401RowF.visibleTextsList, Html401RowF.visibleTexts, List.append_nil] using hfinal
                          · simp only [hFlex, Bool.false_eq_true, ↓reduceIte]
                            have hkids :
                                Html401NodeF.visibleTextsList
                                  (if (d.style.display == .flexCol && decide (d.style.gapPx > 0)) = true then
                                    (insertGapBetween (makeVerticalGapNode d.style.gapPx (lowerStyle d.style bg false).2.2)
                                      (lowerFlexColChunks (lowerStyle d.style bg false).1 nextId children).1,
                                     (lowerFlexColChunks (lowerStyle d.style bg false).1 nextId children).2)
                                  else
                                    lowerNodes (lowerStyle d.style bg false).1 nextId children).1 =
                                ModernNode.visibleTextsList children := by
                              split
                              · rw [visibleTextsList_insertGapBetween _ rfl]
                                exact lowerFlexColChunks_visibleTexts _ nextId children
                              · exact lowerNodes_visibleTexts _ nextId children
                            cases d.href with
                            | none =>
                              rw [visibleTextsList_wrapBox]
                              simp only [Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, List.append_nil]
                              exact hkids
                            | some rawClick =>
                              dsimp only
                              split
                              · rw [visibleTextsList_wrapBox]
                                simp only [Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, List.append_nil]
                                exact hkids
                              · rw [visibleTextsList_wrapBox]
                                simp only [Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, List.append_nil]
                                exact hkids

  private theorem lowerNodes_visibleTexts (bg : RGB) (nextId : Nat) :
      ∀ (ns : List ModernNode),
        Html401NodeF.visibleTextsList (lowerNodes bg nextId ns).1 =
          ModernNode.visibleTextsList ns
    | [] => rfl
    | n :: ns => by
      simp only [lowerNodes, ModernNode.visibleTextsList, Html401NodeF.visibleTextsList_append]
      rw [lowerNode_visibleTexts, lowerNodes_visibleTexts]

  private theorem lowerDetailsChildren_visibleTexts (bg : RGB) (nextId : Nat) :
      ∀ (ns : List ModernNode),
        Html401NodeF.visibleTextsList (lowerDetailsChildren bg nextId ns).1 ++
        Html401NodeF.visibleTextsList (lowerDetailsChildren bg nextId ns).2.1 =
          ModernNode.visibleTextsList ns
    | [] => rfl
    | (.elem d cs) :: rest => by
      unfold lowerDetailsChildren ModernNode.visibleTextsList
      by_cases hsum : (!isDroppedElement d && toLowerAscii d.tag == "summary") = true
      · simp only [hsum, ↓reduceIte]
        rw [lowerNode_visibleTexts, lowerNodes_visibleTexts]
      · simp only [hsum, Bool.false_eq_true, ↓reduceIte]
        by_cases hdrop : isDroppedElement d = true
        · simp only [hdrop, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [lowerDetailsChildren_visibleTexts]
          simp [ModernNode.visibleTexts, hdrop]
        · simp only [hdrop, Bool.false_eq_true, ↓reduceIte]
          simp only [Html401NodeF.visibleTextsList, List.nil_append, Html401NodeF.visibleTextsList_append]
          rw [lowerNode_visibleTexts, lowerNodes_visibleTexts]
    | (.text s) :: rest => by
      unfold lowerDetailsChildren ModernNode.visibleTextsList
      by_cases hws : isWhitespaceString s = true
      · simp only [hws, Bool.false_eq_true, ↓reduceIte]
        simp only [Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, List.cons_append,
                   List.nil_append]
        rw [lowerDetailsChildren_visibleTexts]
        rfl
      · simp only [hws, Bool.false_eq_true, ↓reduceIte]
        simp only [Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, List.nil_append,
                   List.cons_append]
        rw [lowerNodes_visibleTexts]
        rfl

  private theorem lowerTabsPre_visibleTexts (bg : RGB) (wSpec : WidgetSpec) (tabCount : Nat)
      (parentSt : Style2000) (nextId : Nat) :
      ∀ (ns : List ModernNode),
        Html401NodeF.visibleTextsList (lowerTabsPre bg wSpec tabCount parentSt nextId ns).1 =
          ModernNode.visibleTextsList ns
    | [] => rfl
    | (.text s) :: rest => by
      unfold lowerTabsPre ModernNode.visibleTextsList
      simp only [Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, ModernNode.visibleTexts,
                 List.cons_append, List.nil_append]
      congr 1
      exact lowerTabsPre_visibleTexts bg wSpec tabCount parentSt nextId rest
    | (.elem d cs) :: rest => by
      unfold lowerTabsPre ModernNode.visibleTextsList
      cases hdrop : isDroppedElement d with
      | true =>
        simp only [↓reduceIte, ModernNode.visibleTexts, hdrop, List.nil_append]
        exact lowerTabsPre_visibleTexts bg wSpec tabCount parentSt nextId rest
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases htab : isTabElem d = true
        · simp only [htab, Bool.false_eq_true, ↓reduceIte]
          simp only [Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts,
                     Html401RowF.visibleTextsList, Html401RowF.visibleTexts,
                     Html401CellF.visibleTextsList, Html401CellF.visibleTexts,
                     List.append_nil, List.append_assoc]
          rw [lowerNodes_visibleTexts]
          have hhdr := lowerTabsHeader_visibleTexts bg wSpec tabCount parentSt 1 []
            (lowerNodes (lowerStyle d.style bg false).1 nextId cs).2 rest
          simp only [Html401NodeF.visibleTextsList, List.nil_append] at hhdr
          rw [hhdr]
          simp [ModernNode.visibleTexts, hdrop]
        · simp only [htab, Bool.false_eq_true, ↓reduceIte]
          by_cases htl : isTabListElem d = true
          · simp only [htl, Bool.false_eq_true, ↓reduceIte]
            rw [Html401NodeF.visibleTextsList_append, lowerTabsPanels_visibleTexts]
            have hcells := lowerTabListCells_visibleTexts
              (lowerStyle d.style bg false).1 wSpec tabCount parentSt 0 [] nextId cs
            simp only [Html401NodeF.visibleTextsList, List.nil_append] at hcells
            cases hres : (lowerTabListCells
              (lowerStyle d.style bg false).1 wSpec tabCount parentSt 0 [] nextId cs).1 with
            | nil =>
              rw [hres] at hcells
              simp only [List.isEmpty_nil, ↓reduceIte, Html401CellF.visibleTextsList,
                         List.nil_append] at hcells ⊢
              rw [hcells]
              simp [ModernNode.visibleTexts, hdrop]
            | cons c cs' =>
              rw [hres] at hcells
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
                         Html401NodeF.visibleTextsList_append, Html401NodeF.visibleTextsList,
                         Html401NodeF.visibleTexts, Html401RowF.visibleTextsList,
                         Html401RowF.visibleTexts, List.append_nil]
              rw [hcells]
              simp [ModernNode.visibleTexts, hdrop]
          · simp only [htl, Bool.false_eq_true, ↓reduceIte]
            rw [Html401NodeF.visibleTextsList_append, lowerNode_visibleTexts,
                lowerTabsPre_visibleTexts]

  private theorem lowerTabsHeader_visibleTexts (bg : RGB) (wSpec : WidgetSpec) (tabCount : Nat)
      (parentSt : Style2000) (tabIdx : Nat) (pendingWs : List PreHtml401Node) (nextId : Nat) :
      ∀ (ns : List ModernNode),
        let res := lowerTabsHeader bg wSpec tabCount parentSt tabIdx pendingWs nextId ns
        Html401CellF.visibleTextsList res.1 ++ Html401NodeF.visibleTextsList res.2.1 =
          Html401NodeF.visibleTextsList pendingWs ++ ModernNode.visibleTextsList ns
    | [] => by simp [lowerTabsHeader, Html401CellF.visibleTextsList, ModernNode.visibleTextsList]
    | (.text s) :: rest => by
      unfold lowerTabsHeader ModernNode.visibleTextsList
      by_cases hws : isWhitespaceString s = true
      · simp only [hws, Bool.false_eq_true, ↓reduceIte]
        have ih := lowerTabsHeader_visibleTexts bg wSpec tabCount parentSt tabIdx
          (pendingWs ++ [.text s]) nextId rest
        simpa [Html401NodeF.visibleTextsList_append, Html401NodeF.visibleTextsList,
               Html401NodeF.visibleTexts, ModernNode.visibleTexts, List.append_assoc] using ih
      · simp only [hws, Bool.false_eq_true, ↓reduceIte]
        simp only [Html401CellF.visibleTextsList, List.nil_append,
                   Html401NodeF.visibleTextsList_append, Html401NodeF.visibleTextsList,
                   Html401NodeF.visibleTexts, ModernNode.visibleTexts]
        rw [lowerNodes_visibleTexts]
    | (.elem d cs) :: rest => by
      unfold lowerTabsHeader ModernNode.visibleTextsList
      cases hdrop : isDroppedElement d with
      | true =>
        simp only [↓reduceIte, ModernNode.visibleTexts, hdrop, List.nil_append]
        exact lowerTabsHeader_visibleTexts bg wSpec tabCount parentSt tabIdx pendingWs nextId rest
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases htab : (isTabElem d && decide (tabIdx < tabCount)) = true
        · simp only [htab, Bool.false_eq_true, ↓reduceIte]
          simp only [Html401CellF.visibleTextsList, Html401CellF.visibleTexts,
                     Html401NodeF.visibleTextsList_append, Html401NodeF.visibleTextsList,
                     Html401NodeF.visibleTexts, List.append_nil, List.append_assoc]
          rw [lowerNodes_visibleTexts]
          have ih := lowerTabsHeader_visibleTexts bg wSpec tabCount parentSt (tabIdx + 1) []
            (lowerNodes (lowerStyle d.style bg false).1 nextId cs).2 rest
          simp only [Html401NodeF.visibleTextsList, List.nil_append] at ih
          rw [ih]
          simp [ModernNode.visibleTexts, hdrop]
        · simp only [htab, Bool.false_eq_true, ↓reduceIte]
          by_cases hpan : (isTabPanelElem d && decide (0 < tabCount)) = true
          · simp only [hpan, Bool.false_eq_true, ↓reduceIte]
            simp only [Html401CellF.visibleTextsList, List.nil_append,
                       Html401NodeF.visibleTextsList_append, Html401NodeF.visibleTextsList,
                       Html401NodeF.visibleTexts]
            rw [lowerNodes_visibleTexts, lowerTabsPanels_visibleTexts]
            simp [ModernNode.visibleTexts, hdrop]
          · simp only [hpan, Bool.false_eq_true, ↓reduceIte]
            simp only [Html401CellF.visibleTextsList, List.nil_append,
                       Html401NodeF.visibleTextsList_append]
            rw [lowerNode_visibleTexts, lowerNodes_visibleTexts]

  private theorem lowerTabListCells_visibleTexts (bg : RGB) (wSpec : WidgetSpec) (tabCount : Nat)
      (parentSt : Style2000) (tabIdx : Nat) (pendingWs : List PreHtml401Node) (nextId : Nat) :
      ∀ (ns : List ModernNode),
        let res := lowerTabListCells bg wSpec tabCount parentSt tabIdx pendingWs nextId ns
        Html401CellF.visibleTextsList res.1 ++ Html401NodeF.visibleTextsList res.2.1 =
          Html401NodeF.visibleTextsList pendingWs ++ ModernNode.visibleTextsList ns
    | [] => by simp [lowerTabListCells, Html401CellF.visibleTextsList, ModernNode.visibleTextsList]
    | (.text s) :: rest => by
      unfold lowerTabListCells ModernNode.visibleTextsList
      by_cases hws : isWhitespaceString s = true
      · simp only [hws, Bool.false_eq_true, ↓reduceIte]
        have ih := lowerTabListCells_visibleTexts bg wSpec tabCount parentSt tabIdx
          (pendingWs ++ [.text s]) nextId rest
        simpa [Html401NodeF.visibleTextsList_append, Html401NodeF.visibleTextsList,
               Html401NodeF.visibleTexts, ModernNode.visibleTexts, List.append_assoc] using ih
      · simp only [hws, Bool.false_eq_true, ↓reduceIte]
        simp only [Html401CellF.visibleTextsList, Html401CellF.visibleTexts,
                   Html401NodeF.visibleTextsList_append, Html401NodeF.visibleTextsList,
                   Html401NodeF.visibleTexts, ModernNode.visibleTexts, List.append_assoc]
        have ih := lowerTabListCells_visibleTexts bg wSpec tabCount parentSt tabIdx [] nextId rest
        simp only [Html401NodeF.visibleTextsList, List.nil_append] at ih
        rw [ih]
        simp
    | (.elem d cs) :: rest => by
      unfold lowerTabListCells ModernNode.visibleTextsList
      cases hdrop : isDroppedElement d with
      | true =>
        simp only [↓reduceIte, ModernNode.visibleTexts, hdrop, List.nil_append]
        exact lowerTabListCells_visibleTexts bg wSpec tabCount parentSt tabIdx pendingWs nextId rest
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases htab : (isTabElem d && decide (tabIdx < tabCount)) = true
        · simp only [htab, Bool.false_eq_true, ↓reduceIte]
          simp only [Html401CellF.visibleTextsList, Html401CellF.visibleTexts,
                     Html401NodeF.visibleTextsList_append, Html401NodeF.visibleTextsList,
                     Html401NodeF.visibleTexts, List.append_nil, List.append_assoc]
          rw [lowerNodes_visibleTexts]
          have ih := lowerTabListCells_visibleTexts bg wSpec tabCount parentSt (tabIdx + 1) []
            (lowerNodes (lowerStyle d.style bg false).1 nextId cs).2 rest
          simp only [Html401NodeF.visibleTextsList, List.nil_append] at ih
          rw [ih]
          simp [ModernNode.visibleTexts, hdrop]
        · simp only [htab, Bool.false_eq_true, ↓reduceIte]
          simp only [Html401CellF.visibleTextsList, Html401CellF.visibleTexts,
                     Html401NodeF.visibleTextsList_append, List.append_assoc]
          rw [lowerNode_visibleTexts]
          have ih := lowerTabListCells_visibleTexts bg wSpec tabCount parentSt tabIdx []
            (lowerNode bg nextId (.elem d cs)).2 rest
          simp only [Html401NodeF.visibleTextsList, List.nil_append] at ih
          rw [ih]

  private theorem lowerTabsPanels_visibleTexts (bg : RGB) (wSpec : WidgetSpec) (tabCount : Nat)
      (parentSt : Style2000) (panelIdx : Nat) (nextId : Nat) :
      ∀ (ns : List ModernNode),
        Html401NodeF.visibleTextsList (lowerTabsPanels bg wSpec tabCount parentSt panelIdx nextId ns).1 =
          ModernNode.visibleTextsList ns
    | [] => rfl
    | (.text s) :: rest => by
      unfold lowerTabsPanels ModernNode.visibleTextsList
      by_cases hws : isWhitespaceString s = true
      · simp only [hws, Bool.false_eq_true, ↓reduceIte,
                   Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts,
                   ModernNode.visibleTexts, List.cons_append, List.nil_append]
        congr 1
        exact lowerTabsPanels_visibleTexts bg wSpec tabCount parentSt panelIdx nextId rest
      · simp only [hws, Bool.false_eq_true, ↓reduceIte,
                   Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts,
                   ModernNode.visibleTexts, List.cons_append, List.nil_append]
        congr 1
        exact lowerNodes_visibleTexts bg nextId rest
    | (.elem d cs) :: rest => by
      unfold lowerTabsPanels ModernNode.visibleTextsList
      cases hdrop : isDroppedElement d with
      | true =>
        simp only [↓reduceIte, ModernNode.visibleTexts, hdrop, List.nil_append]
        exact lowerTabsPanels_visibleTexts bg wSpec tabCount parentSt panelIdx nextId rest
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hpan : (isTabPanelElem d && decide (panelIdx < tabCount)) = true
        · simp only [hpan, Bool.false_eq_true, ↓reduceIte,
                     Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts]
          rw [lowerNodes_visibleTexts, lowerTabsPanels_visibleTexts]
          simp [ModernNode.visibleTexts, hdrop]
        · simp only [hpan, Bool.false_eq_true, ↓reduceIte]
          rw [Html401NodeF.visibleTextsList_append, lowerNode_visibleTexts, lowerNodes_visibleTexts]

  private theorem lowerTableRows_visibleTexts (bg : RGB) (tableSt : Style2000) (nextId : Nat) :
      ∀ (ns : List ModernNode),
        Html401RowF.visibleTextsList (lowerTableRows bg tableSt nextId ns).1 =
          ModernNode.visibleTextsList ns
    | [] => rfl
    | (.text s) :: rest => by
      unfold lowerTableRows ModernNode.visibleTextsList
      simp only [Html401RowF.visibleTextsList, Html401RowF.visibleTexts,
                 Html401CellF.visibleTextsList, Html401CellF.visibleTexts,
                 Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts,
                 ModernNode.visibleTexts, List.append_nil]
      rw [lowerTableRows_visibleTexts]
    | (.elem d cs) :: rest => by
      unfold lowerTableRows ModernNode.visibleTextsList
      cases hdrop : isDroppedElement d with
      | true =>
        simp only [↓reduceIte, ModernNode.visibleTexts, hdrop, List.nil_append]
        exact lowerTableRows_visibleTexts bg tableSt nextId rest
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hsec : (toLowerAscii d.tag == "thead" || toLowerAscii d.tag == "tbody" || toLowerAscii d.tag == "tfoot") = true
        · simp only [hsec, Bool.false_eq_true, ↓reduceIte]
          rw [Html401RowF.visibleTextsList_append,
              lowerTableRows_visibleTexts, lowerTableRows_visibleTexts]
          simp [ModernNode.visibleTexts, hdrop]
        · simp only [hsec, Bool.false_eq_true, ↓reduceIte]
          by_cases htr : ((toLowerAscii d.tag == "tr" || d.style.display == .tableRow) && toLowerAscii d.tag != "a") = true
          · simp only [htr, Bool.false_eq_true, ↓reduceIte]
            simp only [Html401RowF.visibleTextsList, Html401RowF.visibleTexts]
            rw [lowerRowCells_visibleTexts, lowerTableRows_visibleTexts]
            simp [ModernNode.visibleTexts, hdrop]
          · simp only [htr, Bool.false_eq_true, ↓reduceIte]
            simp only [Html401RowF.visibleTextsList, Html401RowF.visibleTexts,
                       Html401CellF.visibleTextsList, Html401CellF.visibleTexts, List.append_nil]
            rw [lowerNode_visibleTexts, lowerTableRows_visibleTexts]

  private theorem lowerRowCells_visibleTexts (bg : RGB) (rowSt : Style2000) (nextId : Nat) :
      ∀ (ns : List ModernNode),
        Html401CellF.visibleTextsList (lowerRowCells bg rowSt nextId ns).1 =
          ModernNode.visibleTextsList ns
    | [] => rfl
    | (.text s) :: rest => by
      unfold lowerRowCells ModernNode.visibleTextsList
      simp only [Html401CellF.visibleTextsList, Html401CellF.visibleTexts,
                 Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts,
                 ModernNode.visibleTexts, List.append_nil]
      rw [lowerRowCells_visibleTexts]
    | (.elem d cs) :: rest => by
      unfold lowerRowCells ModernNode.visibleTextsList
      cases hdrop : isDroppedElement d with
      | true =>
        simp only [↓reduceIte, ModernNode.visibleTexts, hdrop, List.nil_append]
        exact lowerRowCells_visibleTexts bg rowSt nextId rest
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases htd : ((toLowerAscii d.tag == "td" || toLowerAscii d.tag == "th" || d.style.display == .tableCell) && toLowerAscii d.tag != "a") = true
        · simp only [htd, Bool.false_eq_true, ↓reduceIte]
          simp only [Html401CellF.visibleTextsList, Html401CellF.visibleTexts]
          rw [lowerNodes_visibleTexts, lowerRowCells_visibleTexts]
          simp [ModernNode.visibleTexts, hdrop]
        · simp only [htd, Bool.false_eq_true, ↓reduceIte]
          simp only [Html401CellF.visibleTextsList, Html401CellF.visibleTexts]
          rw [lowerNode_visibleTexts, lowerRowCells_visibleTexts]

  private theorem lowerLayoutCells_visibleTexts (bg : RGB) (cellSt : Style2000) (valign : VAlign)
      (cellHAlign : Option HAlign) (nextId : Nat) :
      ∀ (ns : List ModernNode),
        Html401CellF.visibleTextsList (lowerLayoutCells bg cellSt valign cellHAlign nextId ns).1 =
          ModernNode.visibleTextsList ns
    | [] => rfl
    | n :: ns => by
      unfold lowerLayoutCells ModernNode.visibleTextsList
      cases hdrop : isDroppedNode n with
      | true =>
        simp only [↓reduceIte]
        rw [lowerLayoutCells_visibleTexts]
        cases n with
        | text _ => simp [isDroppedNode] at hdrop
        | elem d cs =>
          simp only [isDroppedNode] at hdrop
          simp [ModernNode.visibleTexts, hdrop]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        simp only [Html401CellF.visibleTextsList, Html401CellF.visibleTexts]
        rw [lowerNode_visibleTexts, lowerLayoutCells_visibleTexts]

  private theorem lowerFlexColChunks_visibleTexts (bg : RGB) (nextId : Nat) :
      ∀ (ns : List ModernNode),
        ((lowerFlexColChunks bg nextId ns).1.map Html401NodeF.visibleTextsList).flatten =
          ModernNode.visibleTextsList ns
    | [] => rfl
    | n :: ns => by
      unfold lowerFlexColChunks ModernNode.visibleTextsList
      cases hdrop : isDroppedNode n with
      | true =>
        simp only [↓reduceIte]
        rw [lowerFlexColChunks_visibleTexts]
        cases n with
        | text _ => simp [isDroppedNode] at hdrop
        | elem d cs =>
          simp only [isDroppedNode] at hdrop
          simp [ModernNode.visibleTexts, hdrop]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.flatten_cons]
        rw [lowerNode_visibleTexts, lowerFlexColChunks_visibleTexts]
end

mutual
  private theorem clampNodeWidths_visibleTexts (maxW : Nat) :
      ∀ (n : PreHtml401Node), (clampNodeWidths maxW n).visibleTexts = n.visibleTexts
    | .text _ => rfl
    | .br => rfl
    | .hr _ => rfl
    | .container _ _ _ cs => clampNodeWidthsList_visibleTexts _ cs
    | .link _ _ _ cs => clampNodeWidthsList_visibleTexts _ cs
    | .form _ _ _ _ cs => clampNodeWidthsList_visibleTexts _ cs
    | .button _ _ _ cs => clampNodeWidthsList_visibleTexts _ cs
    | .actionButton _ _ _ cs => clampNodeWidthsList_visibleTexts _ cs
    | .img _ _ _ _ _ _ => rfl
    | .input _ _ _ _ _ _ => rfl
    | .table _ _ _ _ _ _ _ rows => clampRowWidthsList_visibleTexts _ rows
    | .disclosureTrigger _ _ _ lbl => clampNodeWidthsList_visibleTexts _ lbl
    | .disclosurePanel _ _ cs => clampNodeWidthsList_visibleTexts _ cs
    | .tabTrigger _ _ _ _ _ lbl => clampNodeWidthsList_visibleTexts _ lbl
    | .tabPanel _ _ _ cs => clampNodeWidthsList_visibleTexts _ cs

  private theorem clampNodeWidthsList_visibleTexts (maxW : Nat) :
      ∀ (ns : List PreHtml401Node),
        Html401NodeF.visibleTextsList (clampNodeWidthsList maxW ns) =
          Html401NodeF.visibleTextsList ns
    | [] => rfl
    | n :: ns => by
      simp only [clampNodeWidthsList, Html401NodeF.visibleTextsList]
      rw [clampNodeWidths_visibleTexts, clampNodeWidthsList_visibleTexts]

  private theorem clampRowWidths_visibleTexts (maxW : Nat) :
      ∀ (r : PreHtml401Row), (clampRowWidths maxW r).visibleTexts = r.visibleTexts
    | .mk cells => clampCellWidthsList_visibleTexts _ _ _ cells

  private theorem clampRowWidthsList_visibleTexts (maxW : Nat) :
      ∀ (rs : List PreHtml401Row),
        Html401RowF.visibleTextsList (clampRowWidthsList maxW rs) =
          Html401RowF.visibleTextsList rs
    | [] => rfl
    | r :: rs => by
      simp only [clampRowWidthsList, Html401RowF.visibleTextsList]
      rw [clampRowWidths_visibleTexts, clampRowWidthsList_visibleTexts]

  private theorem clampCellWidths_visibleTexts (maxW total defaultNoneW : Nat) :
      ∀ (c : PreHtml401Cell),
        (clampCellWidths maxW total defaultNoneW c).visibleTexts = c.visibleTexts
    | .mk _ _ _ _ _ _ _ body => clampNodeWidthsList_visibleTexts _ body

  private theorem clampCellWidthsList_visibleTexts (maxW total defaultNoneW : Nat) :
      ∀ (cs : List PreHtml401Cell),
        Html401CellF.visibleTextsList (clampCellWidthsList maxW total defaultNoneW cs) =
          Html401CellF.visibleTextsList cs
    | [] => rfl
    | c :: cs => by
      simp only [clampCellWidthsList, Html401CellF.visibleTextsList]
      rw [clampCellWidths_visibleTexts, clampCellWidthsList_visibleTexts]
end

mutual
  private theorem pruneNode_visibleTexts :
      ∀ (n : PreHtml401Node), Html401NodeF.visibleTextsList (pruneNode n) = n.visibleTexts
    | .text _ => by simp [pruneNode, Html401NodeF.visibleTextsList]
    | .br => rfl
    | .hr _ => rfl
    | .container tag cls attrs cs => by
      unfold pruneNode
      have hcs := pruneNodes_visibleTexts cs
      cases h : pruneNodes cs with
      | nil =>
        rw [h] at hcs
        simp only [Html401NodeF.visibleTextsList] at hcs
        split <;> simp [Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, ← hcs]
      | cons x xs =>
        cases xs with
        | nil =>
          rw [h] at hcs
          simp only [Html401NodeF.visibleTextsList, List.append_nil] at hcs
          dsimp only
          split <;> simp [Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, hcs]
        | cons y ys =>
          rw [h] at hcs
          simp only [Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, List.append_nil]
          exact hcs
    | .link _ _ _ cs => by
      simp only [pruneNode, Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, List.append_nil]
      exact pruneNodes_visibleTexts cs
    | .form _ _ _ _ cs => by
      simp only [pruneNode, Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, List.append_nil]
      exact pruneNodes_visibleTexts cs
    | .button _ _ _ cs => by
      simp only [pruneNode, Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, List.append_nil]
      exact pruneNodes_visibleTexts cs
    | .actionButton _ _ _ cs => by
      simp only [pruneNode, Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, List.append_nil]
      exact pruneNodes_visibleTexts cs
    | .img _ _ _ _ _ _ => rfl
    | .input _ _ _ _ _ _ => rfl
    | .table _ _ _ _ _ _ _ rows => by
      simp only [pruneNode, Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, List.append_nil]
      exact pruneRows_visibleTexts rows
    | .disclosureTrigger _ _ _ lbl => by
      simp only [pruneNode, Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, List.append_nil]
      exact pruneNodes_visibleTexts lbl
    | .disclosurePanel _ _ cs => by
      simp only [pruneNode, Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, List.append_nil]
      exact pruneNodes_visibleTexts cs
    | .tabTrigger _ _ _ _ _ lbl => by
      simp only [pruneNode, Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, List.append_nil]
      exact pruneNodes_visibleTexts lbl
    | .tabPanel _ _ _ cs => by
      simp only [pruneNode, Html401NodeF.visibleTextsList, Html401NodeF.visibleTexts, List.append_nil]
      exact pruneNodes_visibleTexts cs

  private theorem pruneNodes_visibleTexts :
      ∀ (ns : List PreHtml401Node),
        Html401NodeF.visibleTextsList (pruneNodes ns) = Html401NodeF.visibleTextsList ns
    | [] => rfl
    | n :: ns => by
      simp only [pruneNodes, Html401NodeF.visibleTextsList_append, Html401NodeF.visibleTextsList]
      rw [pruneNode_visibleTexts, pruneNodes_visibleTexts]

  private theorem pruneRow_visibleTexts :
      ∀ (r : PreHtml401Row), (pruneRow r).visibleTexts = r.visibleTexts
    | .mk cells => pruneCells_visibleTexts cells

  private theorem pruneRows_visibleTexts :
      ∀ (rs : List PreHtml401Row),
        Html401RowF.visibleTextsList (pruneRows rs) = Html401RowF.visibleTextsList rs
    | [] => rfl
    | r :: rs => by
      simp only [pruneRows, Html401RowF.visibleTextsList]
      rw [pruneRow_visibleTexts, pruneRows_visibleTexts]

  private theorem pruneCell_visibleTexts :
      ∀ (c : PreHtml401Cell), (pruneCell c).visibleTexts = c.visibleTexts
    | .mk _ _ _ _ _ _ _ body => pruneNodes_visibleTexts body

  private theorem pruneCells_visibleTexts :
      ∀ (cs : List PreHtml401Cell),
        Html401CellF.visibleTextsList (pruneCells cs) = Html401CellF.visibleTextsList cs
    | [] => rfl
    | c :: cs => by
      simp only [pruneCells, Html401CellF.visibleTextsList]
      rw [pruneCell_visibleTexts, pruneCells_visibleTexts]
end

/-- Theorem 9: `compile` preserves every visible text string in exact document order. -/
theorem compile_preserves_text (doc : ModernDoc) :
    (compile doc).visibleTexts = doc.visibleTexts := by
  unfold compile internDoc lowerDoc prunePreDoc clampPreDocWidths Html401Doc.visibleTexts ModernDoc.visibleTexts
  dsimp only
  rw [Html401NodeF.visibleTextsList_resolve, pruneNodes_visibleTexts, clampNodeWidthsList_visibleTexts]
  exact lowerNodes_visibleTexts _ 0 doc.body

/-! ## 5. Exact Safe-Link Preservation & XSS Link Prevention -/

private theorem linksList_wrapSplit (outerOpt : Option Style2000)
    (nodes : List PreHtml401Node) :
    Html401NodeF.linksList (wrapSplit outerOpt nodes) =
      Html401NodeF.linksList nodes := by
  cases outerOpt <;> simp [wrapSplit, Html401NodeF.linksList, Html401NodeF.links]

private theorem linksList_wrapFloatOrCenter (ms : ModernStyle) (wrapSt : Style2000)
    (nodes : List PreHtml401Node) :
    Html401NodeF.linksList (wrapFloatOrCenter ms wrapSt nodes) =
      Html401NodeF.linksList nodes := by
  unfold wrapFloatOrCenter
  cases ms.floatSide with
  | none =>
    dsimp only
    split <;> simp [Html401NodeF.linksList, Html401NodeF.links,
                    Html401RowF.linksList, Html401RowF.links,
                    Html401CellF.linksList, Html401CellF.links]
  | some al =>
    cases al with
    | left =>
      simp [Html401NodeF.linksList, Html401NodeF.links,
            Html401RowF.linksList, Html401RowF.links,
            Html401CellF.linksList, Html401CellF.links]
    | right =>
      simp [Html401NodeF.linksList, Html401NodeF.links,
            Html401RowF.linksList, Html401RowF.links,
            Html401CellF.linksList, Html401CellF.links]
    | center =>
      dsimp only
      split <;> simp [Html401NodeF.linksList, Html401NodeF.links,
                      Html401RowF.linksList, Html401RowF.links,
                      Html401CellF.linksList, Html401CellF.links]

private theorem linksList_wrapBox (ms : ModernStyle) (wrapSt : Style2000)
    (outerOpt : Option Style2000) (nodes : List PreHtml401Node) :
    Html401NodeF.linksList (wrapBox ms wrapSt outerOpt nodes) =
      Html401NodeF.linksList nodes := by
  unfold wrapBox
  rw [linksList_wrapFloatOrCenter, linksList_wrapSplit]

private theorem links_setCellHAlign {C W : Type} (ha : Option HAlign) (c : Html401CellF C W) :
    (setCellHAlign ha c).links = c.links := by
  cases c; rfl

private theorem linksList_setLastCellHAlign {C W : Type} (ha : Option HAlign) :
    ∀ (cs : List (Html401CellF C W)),
      Html401CellF.linksList (setLastCellHAlign ha cs) = Html401CellF.linksList cs
  | [] => rfl
  | [c] => by simp [setLastCellHAlign, Html401CellF.linksList, links_setCellHAlign]
  | c1 :: c2 :: rest => by
    simp only [setLastCellHAlign, Html401CellF.linksList]
    rw [linksList_setLastCellHAlign ha (c2 :: rest)]
    rfl

private theorem linksList_applySpaceBetween {C W : Type}
    (spacer : Html401CellF C W) (hsp : spacer.links = [])
    (cs : List (Html401CellF C W)) :
    Html401CellF.linksList (applySpaceBetween spacer cs) = Html401CellF.linksList cs := by
  cases cs with
  | nil => rfl
  | cons c1 rest =>
    cases rest with
    | nil => rfl
    | cons c2 tl =>
      cases tl with
      | nil =>
        cases c1; cases c2
        simp only [applySpaceBetween]
        split <;> simp [Html401CellF.linksList, Html401CellF.links, hsp]
      | cons c3 tl2 =>
        simp only [applySpaceBetween, Html401CellF.linksList,
                   links_setCellHAlign, linksList_setLastCellHAlign]

private theorem linksList_replicate_empty {C W : Type} (n : Nat)
    (col : { k : Nat // k ≥ 1 }) (cls : C) (wp wpct : Option Nat)
    (ha : Option HAlign) (va : VAlign) (nw : Bool) :
    Html401CellF.linksList
      (List.replicate n (Html401CellF.mk col cls wp wpct ha va nw ([] : List (Html401NodeF C W)))) = [] := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [List.replicate, Html401CellF.linksList, Html401CellF.links,
          Html401NodeF.linksList, ih]

private theorem linksList_chunkGridAux {C W : Type} (cols : Nat) (h : cols ≥ 1)
    (col : { k : Nat // k ≥ 1 }) (cls : C) (wp wpct : Option Nat)
    (ha : Option HAlign) (va : VAlign) (nw : Bool) :
    ∀ (cells : List (Html401CellF C W)),
      Html401RowF.linksList
        ((chunkGridAux cols h (Html401CellF.mk col cls wp wpct ha va nw []) cells).map Html401RowF.mk) =
      Html401CellF.linksList cells
  | [] => by simp [chunkGridAux, Html401RowF.linksList, Html401CellF.linksList]
  | x :: xs => by
    unfold chunkGridAux
    simp only [List.map_cons, Html401RowF.linksList, Html401RowF.links]
    rw [linksList_chunkGridAux cols h col cls wp wpct ha va nw ((x :: xs).drop cols)]
    unfold padRow
    rw [Html401CellF.linksList_append, linksList_replicate_empty, List.append_nil,
        ← Html401CellF.linksList_append, List.take_append_drop]
termination_by cells => cells.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

private theorem linksList_chunkGrid {C W : Type} (cols : Nat) (h : cols ≥ 1)
    (col : { k : Nat // k ≥ 1 }) (cls : C) (wp wpct : Option Nat)
    (ha : Option HAlign) (va : VAlign) (nw : Bool)
    (cells : List (Html401CellF C W)) :
    Html401RowF.linksList
      ((chunkGrid cols (Html401CellF.mk col cls wp wpct ha va nw []) cells).map Html401RowF.mk) =
    Html401CellF.linksList cells := by
  unfold chunkGrid
  simp only [h, ↓reduceDIte]
  exact linksList_chunkGridAux cols h col cls wp wpct ha va nw cells

private theorem linksList_insertGapBetween
    (gapNode : PreHtml401Node) (hgap : gapNode.links = [])
    (chunks : List (List PreHtml401Node)) :
    Html401NodeF.linksList (insertGapBetween gapNode chunks) =
      (chunks.map Html401NodeF.linksList).flatten := by
  induction chunks with
  | nil => rfl
  | cons xs rest ih =>
    cases rest with
    | nil => simp [insertGapBetween]
    | cons ys tl =>
      simp only [insertGapBetween, Html401NodeF.linksList_append,
                 Html401NodeF.linksList, hgap, List.nil_append, List.map_cons, List.flatten_cons]
      rw [ih]
      simp [List.map_cons, List.flatten_cons]

private theorem elemSafeLink_of_ne_a (d : ElementData) (h : (toLowerAscii d.tag == "a") = false) :
    elemSafeLink d = [] := by
  unfold elemSafeLink
  simp [h]

private theorem isTabElem_no_link {d : ElementData} (h : isTabElem d = true) :
    elemSafeLink d = [] := by
  unfold isTabElem at h
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  exact h.2

private theorem isTabPanelElem_no_link {d : ElementData} (h : isTabPanelElem d = true) :
    elemSafeLink d = [] := by
  unfold isTabPanelElem at h
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  exact h.2

private theorem isTabListElem_no_link {d : ElementData} (h : isTabListElem d = true) :
    elemSafeLink d = [] := by
  unfold isTabListElem at h
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  exact h.2

mutual
  private theorem lowerNode_links (bg : RGB) (nextId : Nat) :
      ∀ (n : ModernNode),
        Html401NodeF.linksList (lowerNode bg nextId n).1 = n.safeLinks
    | .text _ => rfl
    | .elem d children => by
      unfold lowerNode ModernNode.safeLinks
      cases hdrop : isDroppedElement d with
      | true => simp [Html401NodeF.linksList]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hA : (toLowerAscii d.tag == "a") = true
        · simp only [hA, Bool.false_eq_true, ↓reduceIte]
          unfold elemSafeLink
          simp only [hA, Bool.false_eq_true, ↓reduceIte]
          cases hhref : d.href with
          | none =>
            dsimp only
            rw [linksList_wrapBox]
            simp only [Html401NodeF.linksList, Html401NodeF.links, List.append_nil, List.nil_append]
            exact lowerNodes_links _ nextId children
          | some rawHref =>
            dsimp only
            split
            · rename_i safeHref hsafe
              simp only [hsafe]
              rw [linksList_wrapBox]
              simp only [Html401NodeF.linksList, Html401NodeF.links, List.append_nil, List.cons_append,
                         List.nil_append]
              congr 1
              exact lowerNodes_links _ nextId children
            · rename_i hsafe
              simp only [hsafe]
              rw [linksList_wrapBox]
              simp only [Html401NodeF.linksList, Html401NodeF.links, List.append_nil, List.nil_append]
              exact lowerNodes_links _ nextId children
        · simp only [hA, Bool.false_eq_true, ↓reduceIte]
          have hnoA : (toLowerAscii d.tag == "a") = false := Bool.eq_false_iff.mpr hA
          have hself : elemSafeLink d = [] := elemSafeLink_of_ne_a d hnoA
          rw [hself, List.nil_append]
          by_cases hForm : (toLowerAscii d.tag == "form") = true
          · simp only [hForm, ↓reduceIte]
            have hfkids :
                Html401NodeF.linksList
                  (if (d.style.display == .flexRow) = true then
                    ([Html401NodeF.table
                        { (lowerStyle d.style bg false).2.2 with box := BoxStyle.default, bgColor := none, bgImage := none }
                        .none 0 0 0 none (effectiveWidthPx d.style)
                        (if (lowerLayoutCells (lowerStyle d.style bg false).1 (makeLayoutCellStyle (lowerStyle d.style bg false).2.2 0) d.style.vAlign none nextId children).1.isEmpty then []
                         else [.mk (lowerLayoutCells (lowerStyle d.style bg false).1 (makeLayoutCellStyle (lowerStyle d.style bg false).2.2 0) d.style.vAlign none nextId children).1])],
                     (lowerLayoutCells (lowerStyle d.style bg false).1 (makeLayoutCellStyle (lowerStyle d.style bg false).2.2 0) d.style.vAlign none nextId children).2)
                  else
                    lowerNodes (lowerStyle d.style bg false).1 nextId children).1 =
                ModernNode.safeLinksList children := by
              split
              · have hraw := lowerLayoutCells_links
                  (lowerStyle d.style bg false).1
                  (makeLayoutCellStyle (lowerStyle d.style bg false).2.2 0)
                  d.style.vAlign none nextId children
                cases hcs : (lowerLayoutCells (lowerStyle d.style bg false).1
                    (makeLayoutCellStyle (lowerStyle d.style bg false).2.2 0)
                    d.style.vAlign none nextId children).1 with
                | nil =>
                  rw [hcs] at hraw
                  simpa [Html401NodeF.linksList, Html401NodeF.links, Html401RowF.linksList, Html401CellF.linksList] using hraw
                | cons c cs =>
                  rw [hcs] at hraw
                  simpa [Html401NodeF.linksList, Html401NodeF.links, Html401RowF.linksList, Html401RowF.links, List.append_nil] using hraw
              · exact lowerNodes_links _ nextId children
            cases d.formAction with
            | none =>
              rw [linksList_wrapBox]
              simp only [Html401NodeF.linksList, Html401NodeF.links, List.append_nil]
              exact hfkids
            | some rawAct =>
              dsimp only; split <;> (
                rw [linksList_wrapBox]
                simp only [Html401NodeF.linksList, Html401NodeF.links, List.append_nil]
                exact hfkids)
          simp only [hForm, Bool.false_eq_true, ↓reduceIte]
          by_cases hBtn : (toLowerAscii d.tag == "button") = true
          · simp only [hBtn, ↓reduceIte]
            cases d.href with
            | none =>
              rw [linksList_wrapBox]
              simp only [Html401NodeF.linksList, Html401NodeF.links, List.append_nil]
              exact lowerNodes_links _ nextId children
            | some rawClick =>
              dsimp only; split <;> (
                rw [linksList_wrapBox]
                simp only [Html401NodeF.linksList, Html401NodeF.links, List.append_nil]
                exact lowerNodes_links _ nextId children)
          simp only [hBtn, Bool.false_eq_true, ↓reduceIte]
          by_cases hDet : (toLowerAscii d.tag == "details") = true
          · simp only [hDet, Bool.false_eq_true, ↓reduceIte]
            rw [linksList_wrapBox]
            simp only [Html401NodeF.linksList, Html401NodeF.links, List.append_nil]
            exact lowerDetailsChildren_links _ (nextId + 1) children
          · simp only [hDet, Bool.false_eq_true, ↓reduceIte]
            by_cases hTabs : (d.role == some "tabs" && decide (countTabsWidget children ≥ 2)) = true
            · rw [dif_pos hTabs]
              rw [linksList_wrapBox]
              simp only [Html401NodeF.linksList, Html401NodeF.links, List.append_nil]
              exact lowerTabsPre_links _ _ _ _ (nextId + 1) children
            · rw [dif_neg hTabs]
              by_cases hBr : (toLowerAscii d.tag == "br") = true
              · simp only [hBr, Bool.false_eq_true, ↓reduceIte]
                simp only [Html401NodeF.linksList, Html401NodeF.links, List.nil_append]
                exact lowerNodes_links _ nextId children
              · simp only [hBr, Bool.false_eq_true, ↓reduceIte]
                by_cases hHr : (toLowerAscii d.tag == "hr") = true
                · simp only [hHr, Bool.false_eq_true, ↓reduceIte]
                  rw [Html401NodeF.linksList_append, linksList_wrapBox]
                  simp only [Html401NodeF.linksList, Html401NodeF.links, List.nil_append]
                  exact lowerNodes_links _ nextId children
                · simp only [hHr, Bool.false_eq_true, ↓reduceIte]
                  by_cases hImg : (toLowerAscii d.tag == "img") = true
                  · simp only [hImg, Bool.false_eq_true, ↓reduceIte]
                    cases d.src with
                    | none => exact lowerNodes_links _ nextId children
                    | some rawSrc =>
                      dsimp only
                      split
                      · rw [Html401NodeF.linksList_append, linksList_wrapBox]
                        simp only [Html401NodeF.linksList, Html401NodeF.links, List.nil_append]
                        exact lowerNodes_links _ nextId children
                      · exact lowerNodes_links _ nextId children
                  · simp only [hImg, Bool.false_eq_true, ↓reduceIte]
                    by_cases hInp : (toLowerAscii d.tag == "input") = true
                    · simp only [hInp, Bool.false_eq_true, ↓reduceIte]
                      rw [Html401NodeF.linksList_append, linksList_wrapBox]
                      simp only [Html401NodeF.linksList, Html401NodeF.links, List.nil_append]
                      exact lowerNodes_links _ nextId children
                    · simp only [hInp, Bool.false_eq_true, ↓reduceIte]
                      by_cases hTbl : (toLowerAscii d.tag == "table" || d.style.display == .table) = true
                      · simp only [hTbl, Bool.false_eq_true, ↓reduceIte]
                        rw [linksList_wrapBox]
                        simp only [Html401NodeF.linksList, Html401NodeF.links, List.append_nil]
                        exact lowerTableRows_links _ _ nextId children
                      · simp only [hTbl, Bool.false_eq_true, ↓reduceIte]
                        by_cases hGrid : (d.style.display == .grid && decide (d.style.gridCols ≥ 2)) = true
                        · simp only [hGrid, Bool.false_eq_true, ↓reduceIte]
                          rw [linksList_wrapBox]
                          simp only [Html401NodeF.linksList, Html401NodeF.links, List.append_nil]
                          have hge1 : d.style.gridCols ≥ 1 := by
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hGrid
                            omega
                          rw [linksList_chunkGrid d.style.gridCols hge1]
                          exact lowerLayoutCells_links _ _ _ _ nextId children
                        · simp only [hGrid, Bool.false_eq_true, ↓reduceIte]
                          by_cases hFlex : (d.style.display == .flexRow) = true
                          · simp only [hFlex, Bool.false_eq_true, ↓reduceIte]
                            rw [linksList_wrapBox]
                            simp only [Html401NodeF.linksList, Html401NodeF.links, List.append_nil]
                            let cellHAlign : Option HAlign :=
                              match d.style.justify with
                              | .center => some .center
                              | .end => some .right
                              | _ => none
                            have hraw := lowerLayoutCells_links
                              (lowerStyle d.style bg false).1
                              (makeLayoutCellStyle (lowerStyle d.style bg false).2.2 d.style.gapPx)
                              d.style.vAlign cellHAlign nextId children
                            let spacerCell : PreHtml401Cell :=
                              .mk ⟨1, by omega⟩ (makeLayoutCellStyle (lowerStyle d.style bg false).2.2 d.style.gapPx)
                                none (some 100) none d.style.vAlign false []
                            let finalCells :=
                              if d.style.justify == .spaceBetween then
                                applySpaceBetween spacerCell
                                  (lowerLayoutCells
                                    (lowerStyle d.style bg false).1
                                    (makeLayoutCellStyle (lowerStyle d.style bg false).2.2 d.style.gapPx)
                                    d.style.vAlign cellHAlign nextId children).1
                              else
                                (lowerLayoutCells
                                  (lowerStyle d.style bg false).1
                                  (makeLayoutCellStyle (lowerStyle d.style bg false).2.2 d.style.gapPx)
                                  d.style.vAlign cellHAlign nextId children).1
                            have hfinal : Html401CellF.linksList finalCells =
                                ModernNode.safeLinksList children := by
                              dsimp only [finalCells]
                              split
                              · rw [linksList_applySpaceBetween spacerCell rfl]; exact hraw
                              · exact hraw
                            change Html401RowF.linksList
                              (if finalCells.isEmpty then [] else [.mk finalCells]) =
                              ModernNode.safeLinksList children
                            cases hcs : finalCells with
                            | nil =>
                              rw [hcs] at hfinal
                              simpa [Html401RowF.linksList, Html401CellF.linksList] using hfinal
                            | cons c cs =>
                              rw [hcs] at hfinal
                              simpa [Html401RowF.linksList, Html401RowF.links, List.append_nil] using hfinal
                          · simp only [hFlex, Bool.false_eq_true, ↓reduceIte]
                            have hkids :
                                Html401NodeF.linksList
                                  (if (d.style.display == .flexCol && decide (d.style.gapPx > 0)) = true then
                                    (insertGapBetween (makeVerticalGapNode d.style.gapPx (lowerStyle d.style bg false).2.2)
                                      (lowerFlexColChunks (lowerStyle d.style bg false).1 nextId children).1,
                                     (lowerFlexColChunks (lowerStyle d.style bg false).1 nextId children).2)
                                  else
                                    lowerNodes (lowerStyle d.style bg false).1 nextId children).1 =
                                ModernNode.safeLinksList children := by
                              split
                              · rw [linksList_insertGapBetween _ rfl]
                                exact lowerFlexColChunks_links _ nextId children
                              · exact lowerNodes_links _ nextId children
                            cases d.href with
                            | none =>
                              rw [linksList_wrapBox]
                              simp only [Html401NodeF.linksList, Html401NodeF.links, List.append_nil]
                              exact hkids
                            | some rawClick =>
                              dsimp only
                              split
                              · rw [linksList_wrapBox]
                                simp only [Html401NodeF.linksList, Html401NodeF.links, List.append_nil]
                                exact hkids
                              · rw [linksList_wrapBox]
                                simp only [Html401NodeF.linksList, Html401NodeF.links, List.append_nil]
                                exact hkids

  private theorem lowerNodes_links (bg : RGB) (nextId : Nat) :
      ∀ (ns : List ModernNode),
        Html401NodeF.linksList (lowerNodes bg nextId ns).1 =
          ModernNode.safeLinksList ns
    | [] => rfl
    | n :: ns => by
      simp only [lowerNodes, ModernNode.safeLinksList, Html401NodeF.linksList_append]
      rw [lowerNode_links, lowerNodes_links]

  private theorem lowerDetailsChildren_links (bg : RGB) (nextId : Nat) :
      ∀ (ns : List ModernNode),
        Html401NodeF.linksList (lowerDetailsChildren bg nextId ns).1 ++
        Html401NodeF.linksList (lowerDetailsChildren bg nextId ns).2.1 =
          ModernNode.safeLinksList ns
    | [] => rfl
    | (.elem d cs) :: rest => by
      unfold lowerDetailsChildren ModernNode.safeLinksList
      by_cases hsum : (!isDroppedElement d && toLowerAscii d.tag == "summary") = true
      · simp only [hsum, ↓reduceIte]
        rw [lowerNode_links, lowerNodes_links]
      · simp only [hsum, Bool.false_eq_true, ↓reduceIte]
        by_cases hdrop : isDroppedElement d = true
        · simp only [hdrop, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [lowerDetailsChildren_links]
          simp [ModernNode.safeLinks, hdrop]
        · simp only [hdrop, Bool.false_eq_true, ↓reduceIte]
          simp only [Html401NodeF.linksList, List.nil_append, Html401NodeF.linksList_append]
          rw [lowerNode_links, lowerNodes_links]
    | (.text s) :: rest => by
      unfold lowerDetailsChildren ModernNode.safeLinksList
      by_cases hws : isWhitespaceString s = true
      · simp only [hws, Bool.false_eq_true, ↓reduceIte]
        simp only [Html401NodeF.linksList, Html401NodeF.links, List.nil_append]
        rw [lowerDetailsChildren_links]
        rfl
      · simp only [hws, Bool.false_eq_true, ↓reduceIte]
        simp only [Html401NodeF.linksList, Html401NodeF.links, List.nil_append]
        rw [lowerNodes_links]
        rfl

  private theorem lowerTabsPre_links (bg : RGB) (wSpec : WidgetSpec) (tabCount : Nat)
      (parentSt : Style2000) (nextId : Nat) :
      ∀ (ns : List ModernNode),
        Html401NodeF.linksList (lowerTabsPre bg wSpec tabCount parentSt nextId ns).1 =
          ModernNode.safeLinksList ns
    | [] => rfl
    | (.text s) :: rest => by
      unfold lowerTabsPre ModernNode.safeLinksList
      simp only [Html401NodeF.linksList, Html401NodeF.links, ModernNode.safeLinks, List.nil_append]
      exact lowerTabsPre_links bg wSpec tabCount parentSt nextId rest
    | (.elem d cs) :: rest => by
      unfold lowerTabsPre ModernNode.safeLinksList
      cases hdrop : isDroppedElement d with
      | true =>
        simp only [↓reduceIte, ModernNode.safeLinks, hdrop, List.nil_append]
        exact lowerTabsPre_links bg wSpec tabCount parentSt nextId rest
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases htab : isTabElem d = true
        · simp only [htab, Bool.false_eq_true, ↓reduceIte]
          simp only [Html401NodeF.linksList, Html401NodeF.links,
                     Html401RowF.linksList, Html401RowF.links,
                     Html401CellF.linksList, Html401CellF.links,
                     List.append_nil, List.append_assoc]
          rw [lowerNodes_links]
          have hhdr := lowerTabsHeader_links bg wSpec tabCount parentSt 1 []
            (lowerNodes (lowerStyle d.style bg false).1 nextId cs).2 rest
          simp only [Html401NodeF.linksList, List.nil_append] at hhdr
          rw [hhdr]
          simp [ModernNode.safeLinks, hdrop, isTabElem_no_link htab]
        · simp only [htab, Bool.false_eq_true, ↓reduceIte]
          by_cases htl : isTabListElem d = true
          · simp only [htl, Bool.false_eq_true, ↓reduceIte]
            rw [Html401NodeF.linksList_append, lowerTabsPanels_links]
            have hcells := lowerTabListCells_links
              (lowerStyle d.style bg false).1 wSpec tabCount parentSt 0 [] nextId cs
            simp only [Html401NodeF.linksList, List.nil_append] at hcells
            cases hres : (lowerTabListCells
              (lowerStyle d.style bg false).1 wSpec tabCount parentSt 0 [] nextId cs).1 with
            | nil =>
              rw [hres] at hcells
              simp only [List.isEmpty_nil, ↓reduceIte, Html401CellF.linksList,
                         List.nil_append] at hcells ⊢
              rw [hcells]
              simp [ModernNode.safeLinks, hdrop, isTabListElem_no_link htl]
            | cons c cs' =>
              rw [hres] at hcells
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
                         Html401NodeF.linksList_append, Html401NodeF.linksList,
                         Html401NodeF.links, Html401RowF.linksList,
                         Html401RowF.links, List.append_nil]
              rw [hcells]
              simp [ModernNode.safeLinks, hdrop, isTabListElem_no_link htl]
          · simp only [htl, Bool.false_eq_true, ↓reduceIte]
            rw [Html401NodeF.linksList_append, lowerNode_links, lowerTabsPre_links]

  private theorem lowerTabsHeader_links (bg : RGB) (wSpec : WidgetSpec) (tabCount : Nat)
      (parentSt : Style2000) (tabIdx : Nat) (pendingWs : List PreHtml401Node) (nextId : Nat) :
      ∀ (ns : List ModernNode),
        let res := lowerTabsHeader bg wSpec tabCount parentSt tabIdx pendingWs nextId ns
        Html401CellF.linksList res.1 ++ Html401NodeF.linksList res.2.1 =
          Html401NodeF.linksList pendingWs ++ ModernNode.safeLinksList ns
    | [] => by simp [lowerTabsHeader, Html401CellF.linksList, ModernNode.safeLinksList]
    | (.text s) :: rest => by
      unfold lowerTabsHeader ModernNode.safeLinksList
      by_cases hws : isWhitespaceString s = true
      · simp only [hws, Bool.false_eq_true, ↓reduceIte]
        have ih := lowerTabsHeader_links bg wSpec tabCount parentSt tabIdx
          (pendingWs ++ [.text s]) nextId rest
        simpa [Html401NodeF.linksList_append, Html401NodeF.linksList,
               Html401NodeF.links, ModernNode.safeLinks, List.append_assoc] using ih
      · simp only [hws, Bool.false_eq_true, ↓reduceIte]
        simp only [Html401CellF.linksList, List.nil_append,
                   Html401NodeF.linksList_append, Html401NodeF.linksList,
                   Html401NodeF.links, ModernNode.safeLinks]
        rw [lowerNodes_links]
    | (.elem d cs) :: rest => by
      unfold lowerTabsHeader ModernNode.safeLinksList
      cases hdrop : isDroppedElement d with
      | true =>
        simp only [↓reduceIte, ModernNode.safeLinks, hdrop, List.nil_append]
        exact lowerTabsHeader_links bg wSpec tabCount parentSt tabIdx pendingWs nextId rest
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases htab : (isTabElem d && decide (tabIdx < tabCount)) = true
        · simp only [htab, Bool.false_eq_true, ↓reduceIte]
          have htab1 : isTabElem d = true := (Bool.and_eq_true _ _).mp htab |>.1
          simp only [Html401CellF.linksList, Html401CellF.links,
                     Html401NodeF.linksList_append, Html401NodeF.linksList,
                     Html401NodeF.links, List.append_nil, List.append_assoc]
          rw [lowerNodes_links]
          have ih := lowerTabsHeader_links bg wSpec tabCount parentSt (tabIdx + 1) []
            (lowerNodes (lowerStyle d.style bg false).1 nextId cs).2 rest
          simp only [Html401NodeF.linksList, List.nil_append] at ih
          rw [ih]
          simp [ModernNode.safeLinks, hdrop, isTabElem_no_link htab1]
        · simp only [htab, Bool.false_eq_true, ↓reduceIte]
          by_cases hpan : (isTabPanelElem d && decide (0 < tabCount)) = true
          · simp only [hpan, Bool.false_eq_true, ↓reduceIte]
            have hpan1 : isTabPanelElem d = true := (Bool.and_eq_true _ _).mp hpan |>.1
            simp only [Html401CellF.linksList, List.nil_append,
                       Html401NodeF.linksList_append, Html401NodeF.linksList,
                       Html401NodeF.links]
            rw [lowerNodes_links, lowerTabsPanels_links]
            simp [ModernNode.safeLinks, hdrop, isTabPanelElem_no_link hpan1]
          · simp only [hpan, Bool.false_eq_true, ↓reduceIte]
            simp only [Html401CellF.linksList, List.nil_append,
                       Html401NodeF.linksList_append]
            rw [lowerNode_links, lowerNodes_links]

  private theorem lowerTabListCells_links (bg : RGB) (wSpec : WidgetSpec) (tabCount : Nat)
      (parentSt : Style2000) (tabIdx : Nat) (pendingWs : List PreHtml401Node) (nextId : Nat) :
      ∀ (ns : List ModernNode),
        let res := lowerTabListCells bg wSpec tabCount parentSt tabIdx pendingWs nextId ns
        Html401CellF.linksList res.1 ++ Html401NodeF.linksList res.2.1 =
          Html401NodeF.linksList pendingWs ++ ModernNode.safeLinksList ns
    | [] => by simp [lowerTabListCells, Html401CellF.linksList, ModernNode.safeLinksList]
    | (.text s) :: rest => by
      unfold lowerTabListCells ModernNode.safeLinksList
      by_cases hws : isWhitespaceString s = true
      · simp only [hws, Bool.false_eq_true, ↓reduceIte]
        have ih := lowerTabListCells_links bg wSpec tabCount parentSt tabIdx
          (pendingWs ++ [.text s]) nextId rest
        simpa [Html401NodeF.linksList_append, Html401NodeF.linksList,
               Html401NodeF.links, ModernNode.safeLinks, List.append_assoc] using ih
      · simp only [hws, Bool.false_eq_true, ↓reduceIte]
        simp only [Html401CellF.linksList, Html401CellF.links,
                   Html401NodeF.linksList_append, Html401NodeF.linksList,
                   Html401NodeF.links, ModernNode.safeLinks, List.append_assoc]
        have ih := lowerTabListCells_links bg wSpec tabCount parentSt tabIdx [] nextId rest
        simp only [Html401NodeF.linksList, List.nil_append] at ih
        rw [ih]
        simp
    | (.elem d cs) :: rest => by
      unfold lowerTabListCells ModernNode.safeLinksList
      cases hdrop : isDroppedElement d with
      | true =>
        simp only [↓reduceIte, ModernNode.safeLinks, hdrop, List.nil_append]
        exact lowerTabListCells_links bg wSpec tabCount parentSt tabIdx pendingWs nextId rest
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases htab : (isTabElem d && decide (tabIdx < tabCount)) = true
        · simp only [htab, Bool.false_eq_true, ↓reduceIte]
          have htab1 : isTabElem d = true := (Bool.and_eq_true _ _).mp htab |>.1
          simp only [Html401CellF.linksList, Html401CellF.links,
                     Html401NodeF.linksList_append, Html401NodeF.linksList,
                     Html401NodeF.links, List.append_nil, List.append_assoc]
          rw [lowerNodes_links]
          have ih := lowerTabListCells_links bg wSpec tabCount parentSt (tabIdx + 1) []
            (lowerNodes (lowerStyle d.style bg false).1 nextId cs).2 rest
          simp only [Html401NodeF.linksList, List.nil_append] at ih
          rw [ih]
          simp [ModernNode.safeLinks, hdrop, isTabElem_no_link htab1]
        · simp only [htab, Bool.false_eq_true, ↓reduceIte]
          simp only [Html401CellF.linksList, Html401CellF.links,
                     Html401NodeF.linksList_append, List.append_assoc]
          rw [lowerNode_links]
          have ih := lowerTabListCells_links bg wSpec tabCount parentSt tabIdx []
            (lowerNode bg nextId (.elem d cs)).2 rest
          simp only [Html401NodeF.linksList, List.nil_append] at ih
          rw [ih]

  private theorem lowerTabsPanels_links (bg : RGB) (wSpec : WidgetSpec) (tabCount : Nat)
      (parentSt : Style2000) (panelIdx : Nat) (nextId : Nat) :
      ∀ (ns : List ModernNode),
        Html401NodeF.linksList (lowerTabsPanels bg wSpec tabCount parentSt panelIdx nextId ns).1 =
          ModernNode.safeLinksList ns
    | [] => rfl
    | (.text s) :: rest => by
      unfold lowerTabsPanels ModernNode.safeLinksList
      by_cases hws : isWhitespaceString s = true
      · simp only [hws, Bool.false_eq_true, ↓reduceIte,
                   Html401NodeF.linksList, Html401NodeF.links,
                   ModernNode.safeLinks, List.nil_append]
        exact lowerTabsPanels_links bg wSpec tabCount parentSt panelIdx nextId rest
      · simp only [hws, Bool.false_eq_true, ↓reduceIte,
                   Html401NodeF.linksList, Html401NodeF.links,
                   ModernNode.safeLinks, List.nil_append]
        exact lowerNodes_links bg nextId rest
    | (.elem d cs) :: rest => by
      unfold lowerTabsPanels ModernNode.safeLinksList
      cases hdrop : isDroppedElement d with
      | true =>
        simp only [↓reduceIte, ModernNode.safeLinks, hdrop, List.nil_append]
        exact lowerTabsPanels_links bg wSpec tabCount parentSt panelIdx nextId rest
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hpan : (isTabPanelElem d && decide (panelIdx < tabCount)) = true
        · simp only [hpan, Bool.false_eq_true, ↓reduceIte,
                     Html401NodeF.linksList, Html401NodeF.links]
          have hpan1 : isTabPanelElem d = true := (Bool.and_eq_true _ _).mp hpan |>.1
          rw [lowerNodes_links, lowerTabsPanels_links]
          simp [ModernNode.safeLinks, hdrop, isTabPanelElem_no_link hpan1]
        · simp only [hpan, Bool.false_eq_true, ↓reduceIte]
          rw [Html401NodeF.linksList_append, lowerNode_links, lowerNodes_links]

  private theorem lowerTableRows_links (bg : RGB) (tableSt : Style2000) (nextId : Nat) :
      ∀ (ns : List ModernNode),
        Html401RowF.linksList (lowerTableRows bg tableSt nextId ns).1 =
          ModernNode.safeLinksList ns
    | [] => rfl
    | (.text s) :: rest => by
      unfold lowerTableRows ModernNode.safeLinksList
      simp only [Html401RowF.linksList, Html401RowF.links,
                 Html401CellF.linksList, Html401CellF.links,
                 Html401NodeF.linksList, Html401NodeF.links,
                 ModernNode.safeLinks, List.nil_append]
      rw [lowerTableRows_links]
    | (.elem d cs) :: rest => by
      unfold lowerTableRows ModernNode.safeLinksList
      cases hdrop : isDroppedElement d with
      | true =>
        simp only [↓reduceIte, ModernNode.safeLinks, hdrop, List.nil_append]
        exact lowerTableRows_links bg tableSt nextId rest
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hsec : (toLowerAscii d.tag == "thead" || toLowerAscii d.tag == "tbody" || toLowerAscii d.tag == "tfoot") = true
        · simp only [hsec, Bool.false_eq_true, ↓reduceIte]
          rw [Html401RowF.linksList_append, lowerTableRows_links, lowerTableRows_links]
          have hnoA : (toLowerAscii d.tag == "a") = false := by
            simp only [Bool.or_eq_true, beq_iff_eq] at hsec
            rcases hsec with ((h | h) | h) <;> (rw [h]; decide)
          simp [ModernNode.safeLinks, hdrop, elemSafeLink_of_ne_a d hnoA]
        · simp only [hsec, Bool.false_eq_true, ↓reduceIte]
          by_cases htr : ((toLowerAscii d.tag == "tr" || d.style.display == .tableRow) && toLowerAscii d.tag != "a") = true
          · simp only [htr, Bool.false_eq_true, ↓reduceIte]
            simp only [Html401RowF.linksList, Html401RowF.links]
            rw [lowerRowCells_links, lowerTableRows_links]
            have hnoA : (toLowerAscii d.tag == "a") = false := by
              simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at htr
              exact beq_false_of_ne htr.2
            simp [ModernNode.safeLinks, hdrop, elemSafeLink_of_ne_a d hnoA]
          · simp only [htr, Bool.false_eq_true, ↓reduceIte]
            simp only [Html401RowF.linksList, Html401RowF.links,
                       Html401CellF.linksList, Html401CellF.links, List.append_nil]
            rw [lowerNode_links, lowerTableRows_links]

  private theorem lowerRowCells_links (bg : RGB) (rowSt : Style2000) (nextId : Nat) :
      ∀ (ns : List ModernNode),
        Html401CellF.linksList (lowerRowCells bg rowSt nextId ns).1 =
          ModernNode.safeLinksList ns
    | [] => rfl
    | (.text s) :: rest => by
      unfold lowerRowCells ModernNode.safeLinksList
      simp only [Html401CellF.linksList, Html401CellF.links,
                 Html401NodeF.linksList, Html401NodeF.links,
                 ModernNode.safeLinks, List.nil_append]
      rw [lowerRowCells_links]
    | (.elem d cs) :: rest => by
      unfold lowerRowCells ModernNode.safeLinksList
      cases hdrop : isDroppedElement d with
      | true =>
        simp only [↓reduceIte, ModernNode.safeLinks, hdrop, List.nil_append]
        exact lowerRowCells_links bg rowSt nextId rest
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases htd : ((toLowerAscii d.tag == "td" || toLowerAscii d.tag == "th" || d.style.display == .tableCell) && toLowerAscii d.tag != "a") = true
        · simp only [htd, Bool.false_eq_true, ↓reduceIte]
          simp only [Html401CellF.linksList, Html401CellF.links]
          rw [lowerNodes_links, lowerRowCells_links]
          have hnoA : (toLowerAscii d.tag == "a") = false := by
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at htd
            exact beq_false_of_ne htd.2
          simp [ModernNode.safeLinks, hdrop, elemSafeLink_of_ne_a d hnoA]
        · simp only [htd, Bool.false_eq_true, ↓reduceIte]
          simp only [Html401CellF.linksList, Html401CellF.links]
          rw [lowerNode_links, lowerRowCells_links]

  private theorem lowerLayoutCells_links (bg : RGB) (cellSt : Style2000) (valign : VAlign)
      (cellHAlign : Option HAlign) (nextId : Nat) :
      ∀ (ns : List ModernNode),
        Html401CellF.linksList (lowerLayoutCells bg cellSt valign cellHAlign nextId ns).1 =
          ModernNode.safeLinksList ns
    | [] => rfl
    | n :: ns => by
      unfold lowerLayoutCells ModernNode.safeLinksList
      cases hdrop : isDroppedNode n with
      | true =>
        simp only [↓reduceIte]
        rw [lowerLayoutCells_links]
        cases n with
        | text _ => simp [isDroppedNode] at hdrop
        | elem d cs =>
          simp only [isDroppedNode] at hdrop
          simp [ModernNode.safeLinks, hdrop]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        simp only [Html401CellF.linksList, Html401CellF.links]
        rw [lowerNode_links, lowerLayoutCells_links]

  private theorem lowerFlexColChunks_links (bg : RGB) (nextId : Nat) :
      ∀ (ns : List ModernNode),
        ((lowerFlexColChunks bg nextId ns).1.map Html401NodeF.linksList).flatten =
          ModernNode.safeLinksList ns
    | [] => rfl
    | n :: ns => by
      unfold lowerFlexColChunks ModernNode.safeLinksList
      cases hdrop : isDroppedNode n with
      | true =>
        simp only [↓reduceIte]
        rw [lowerFlexColChunks_links]
        cases n with
        | text _ => simp [isDroppedNode] at hdrop
        | elem d cs =>
          simp only [isDroppedNode] at hdrop
          simp [ModernNode.safeLinks, hdrop]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.flatten_cons]
        rw [lowerNode_links, lowerFlexColChunks_links]
end

mutual
  private theorem clampNodeWidths_links (maxW : Nat) :
      ∀ (n : PreHtml401Node), (clampNodeWidths maxW n).links = n.links
    | .text _ => rfl
    | .br => rfl
    | .hr _ => rfl
    | .container _ _ _ cs => clampNodeWidthsList_links _ cs
    | .link _ _ _ cs => by
      simp only [clampNodeWidths, Html401NodeF.links]
      rw [clampNodeWidthsList_links]
    | .form _ _ _ _ cs => clampNodeWidthsList_links _ cs
    | .button _ _ _ cs => clampNodeWidthsList_links _ cs
    | .actionButton _ _ _ cs => clampNodeWidthsList_links _ cs
    | .img _ _ _ _ _ _ => rfl
    | .input _ _ _ _ _ _ => rfl
    | .table _ _ _ _ _ _ _ rows => clampRowWidthsList_links _ rows
    | .disclosureTrigger _ _ _ lbl => clampNodeWidthsList_links _ lbl
    | .disclosurePanel _ _ cs => clampNodeWidthsList_links _ cs
    | .tabTrigger _ _ _ _ _ lbl => clampNodeWidthsList_links _ lbl
    | .tabPanel _ _ _ cs => clampNodeWidthsList_links _ cs

  private theorem clampNodeWidthsList_links (maxW : Nat) :
      ∀ (ns : List PreHtml401Node),
        Html401NodeF.linksList (clampNodeWidthsList maxW ns) =
          Html401NodeF.linksList ns
    | [] => rfl
    | n :: ns => by
      simp only [clampNodeWidthsList, Html401NodeF.linksList]
      rw [clampNodeWidths_links, clampNodeWidthsList_links]

  private theorem clampRowWidths_links (maxW : Nat) :
      ∀ (r : PreHtml401Row), (clampRowWidths maxW r).links = r.links
    | .mk cells => clampCellWidthsList_links _ _ _ cells

  private theorem clampRowWidthsList_links (maxW : Nat) :
      ∀ (rs : List PreHtml401Row),
        Html401RowF.linksList (clampRowWidthsList maxW rs) =
          Html401RowF.linksList rs
    | [] => rfl
    | r :: rs => by
      simp only [clampRowWidthsList, Html401RowF.linksList]
      rw [clampRowWidths_links, clampRowWidthsList_links]

  private theorem clampCellWidths_links (maxW total defaultNoneW : Nat) :
      ∀ (c : PreHtml401Cell),
        (clampCellWidths maxW total defaultNoneW c).links = c.links
    | .mk _ _ _ _ _ _ _ body => clampNodeWidthsList_links _ body

  private theorem clampCellWidthsList_links (maxW total defaultNoneW : Nat) :
      ∀ (cs : List PreHtml401Cell),
        Html401CellF.linksList (clampCellWidthsList maxW total defaultNoneW cs) =
          Html401CellF.linksList cs
    | [] => rfl
    | c :: cs => by
      simp only [clampCellWidthsList, Html401CellF.linksList]
      rw [clampCellWidths_links, clampCellWidthsList_links]
end

mutual
  private theorem pruneNode_links :
      ∀ (n : PreHtml401Node), Html401NodeF.linksList (pruneNode n) = n.links
    | .text _ => rfl
    | .br => rfl
    | .hr _ => rfl
    | .container tag cls attrs cs => by
      unfold pruneNode
      have hcs := pruneNodes_links cs
      cases h : pruneNodes cs with
      | nil =>
        rw [h] at hcs
        simp only [Html401NodeF.linksList] at hcs
        split <;> simp [Html401NodeF.linksList, Html401NodeF.links, ← hcs]
      | cons x xs =>
        cases xs with
        | nil =>
          rw [h] at hcs
          simp only [Html401NodeF.linksList, List.append_nil] at hcs
          dsimp only
          split <;> simp [Html401NodeF.linksList, Html401NodeF.links, hcs]
        | cons y ys =>
          rw [h] at hcs
          simp only [Html401NodeF.linksList, Html401NodeF.links, List.append_nil]
          exact hcs
    | .link _ _ _ cs => by
      simp only [pruneNode, Html401NodeF.linksList, Html401NodeF.links, List.append_nil]
      rw [pruneNodes_links]
    | .form _ _ _ _ cs => by
      simp only [pruneNode, Html401NodeF.linksList, Html401NodeF.links, List.append_nil]
      exact pruneNodes_links cs
    | .button _ _ _ cs => by
      simp only [pruneNode, Html401NodeF.linksList, Html401NodeF.links, List.append_nil]
      exact pruneNodes_links cs
    | .actionButton _ _ _ cs => by
      simp only [pruneNode, Html401NodeF.linksList, Html401NodeF.links, List.append_nil]
      exact pruneNodes_links cs
    | .img _ _ _ _ _ _ => rfl
    | .input _ _ _ _ _ _ => rfl
    | .table _ _ _ _ _ _ _ rows => by
      simp only [pruneNode, Html401NodeF.linksList, Html401NodeF.links, List.append_nil]
      exact pruneRows_links rows
    | .disclosureTrigger _ _ _ lbl => by
      simp only [pruneNode, Html401NodeF.linksList, Html401NodeF.links, List.append_nil]
      exact pruneNodes_links lbl
    | .disclosurePanel _ _ cs => by
      simp only [pruneNode, Html401NodeF.linksList, Html401NodeF.links, List.append_nil]
      exact pruneNodes_links cs
    | .tabTrigger _ _ _ _ _ lbl => by
      simp only [pruneNode, Html401NodeF.linksList, Html401NodeF.links, List.append_nil]
      exact pruneNodes_links lbl
    | .tabPanel _ _ _ cs => by
      simp only [pruneNode, Html401NodeF.linksList, Html401NodeF.links, List.append_nil]
      exact pruneNodes_links cs

  private theorem pruneNodes_links :
      ∀ (ns : List PreHtml401Node),
        Html401NodeF.linksList (pruneNodes ns) = Html401NodeF.linksList ns
    | [] => rfl
    | n :: ns => by
      simp only [pruneNodes, Html401NodeF.linksList_append, Html401NodeF.linksList]
      rw [pruneNode_links, pruneNodes_links]

  private theorem pruneRow_links :
      ∀ (r : PreHtml401Row), (pruneRow r).links = r.links
    | .mk cells => pruneCells_links cells

  private theorem pruneRows_links :
      ∀ (rs : List PreHtml401Row),
        Html401RowF.linksList (pruneRows rs) = Html401RowF.linksList rs
    | [] => rfl
    | r :: rs => by
      simp only [pruneRows, Html401RowF.linksList]
      rw [pruneRow_links, pruneRows_links]

  private theorem pruneCell_links :
      ∀ (c : PreHtml401Cell), (pruneCell c).links = c.links
    | .mk _ _ _ _ _ _ _ body => pruneNodes_links body

  private theorem pruneCells_links :
      ∀ (cs : List PreHtml401Cell),
        Html401CellF.linksList (pruneCells cs) = Html401CellF.linksList cs
    | [] => rfl
    | c :: cs => by
      simp only [pruneCells, Html401CellF.linksList]
      rw [pruneCell_links, pruneCells_links]
end

/-- Theorem 10: `compile` preserves every safe `<a href>` link in exact document order. -/
theorem compile_preserves_links (doc : ModernDoc) :
    (compile doc).links = doc.safeLinks := by
  unfold compile internDoc lowerDoc prunePreDoc clampPreDocWidths Html401Doc.links ModernDoc.safeLinks
  dsimp only
  rw [Html401NodeF.linksList_resolve, pruneNodes_links, clampNodeWidthsList_links]
  exact lowerNodes_links _ 0 doc.body

private theorem BoxStyle.widthBounded_mono {w₁ w₂ : Nat} (hle : w₁ ≤ w₂) {b : BoxStyle}
    (hb : b.widthBounded w₁) : b.widthBounded w₂ := by
  cases b with
  | sized w h m =>
    cases w with
    | none => trivial
    | some px => exact Nat.le_trans hb hle
  | framed _ _ _ _ => trivial

mutual
  private theorem clampNodeWidths_usedClasses_bounded (maxW : Nat) :
      ∀ (n : PreHtml401Node) (st : Style2000),
        st ∈ (clampNodeWidths maxW n).usedClasses → st.box.widthBounded maxW
    | .text _, _, h => nomatch h
    | .br, _, h => nomatch h
    | .hr cls, st, h => by
      simp only [clampNodeWidths, Html401NodeF.usedClasses, List.mem_cons, List.not_mem_nil, or_false] at h
      subst h
      exact BoxStyle.clampWidth_bounded maxW cls.box
    | .container _ cls _ cs, st, h => by
      simp only [clampNodeWidths, Html401NodeF.usedClasses, List.mem_cons] at h
      cases h with
      | inl heq => subst heq; exact BoxStyle.clampWidth_bounded maxW cls.box
      | inr htail =>
        have hle : (match (clampStyleWidth maxW cls).box with
            | .sized (some w) _ _ => if w > 0 then min w maxW else maxW
            | _ => maxW) ≤ maxW := by
          cases (clampStyleWidth maxW cls).box with
          | sized w _ _ =>
            cases w with
            | none => exact Nat.le_refl _
            | some px => dsimp only; split; exact Nat.min_le_right _ _; exact Nat.le_refl _
          | framed _ _ _ _ => exact Nat.le_refl _
        exact BoxStyle.widthBounded_mono hle (clampNodeWidthsList_usedClasses_bounded _ cs st htail)
    | .link _ _ cls cs, st, h => by
      simp only [clampNodeWidths, Html401NodeF.usedClasses, List.mem_cons] at h
      cases h with
      | inl heq => subst heq; exact BoxStyle.clampWidth_bounded maxW cls.box
      | inr htail => exact clampNodeWidthsList_usedClasses_bounded maxW cs st htail
    | .form _ _ _ cls cs, st, h => by
      simp only [clampNodeWidths, Html401NodeF.usedClasses, List.mem_cons] at h
      cases h with
      | inl heq => subst heq; exact BoxStyle.clampWidth_bounded maxW cls.box
      | inr htail => exact clampNodeWidthsList_usedClasses_bounded maxW cs st htail
    | .button _ _ cls cs, st, h => by
      simp only [clampNodeWidths, Html401NodeF.usedClasses, List.mem_cons] at h
      cases h with
      | inl heq => subst heq; exact BoxStyle.clampWidth_bounded maxW cls.box
      | inr htail => exact clampNodeWidthsList_usedClasses_bounded maxW cs st htail
    | .actionButton _ _ cls cs, st, h => by
      simp only [clampNodeWidths, Html401NodeF.usedClasses, List.mem_cons] at h
      cases h with
      | inl heq => subst heq; exact BoxStyle.clampWidth_bounded maxW cls.box
      | inr htail => exact clampNodeWidthsList_usedClasses_bounded maxW cs st htail
    | .img _ _ _ _ _ cls, st, h => by
      simp only [clampNodeWidths, Html401NodeF.usedClasses, List.mem_cons, List.not_mem_nil, or_false] at h
      subst h
      exact BoxStyle.clampWidth_bounded maxW cls.box
    | .input _ _ _ _ _ cls, st, h => by
      simp only [clampNodeWidths, Html401NodeF.usedClasses, List.mem_cons, List.not_mem_nil, or_false] at h
      subst h
      exact BoxStyle.clampWidth_bounded maxW cls.box
    | .table cls _ _ _ _ _ wpx rows, st, h => by
      simp only [clampNodeWidths, Html401NodeF.usedClasses, List.mem_cons] at h
      cases h with
      | inl heq => subst heq; exact BoxStyle.clampWidth_bounded maxW cls.box
      | inr htail =>
        have hle : (match wpx.map (fun w => min w maxW) with
            | some w => if w > 0 then w else maxW
            | none => maxW) ≤ maxW := by
          cases wpx with
          | none => exact Nat.le_refl _
          | some px =>
            dsimp only [Option.map]
            split
            · exact Nat.min_le_right _ _
            · exact Nat.le_refl _
        exact BoxStyle.widthBounded_mono hle (clampRowWidthsList_usedClasses_bounded _ rows st htail)
    | .disclosureTrigger _ _ cls lbl, st, h => by
      simp only [clampNodeWidths, Html401NodeF.usedClasses, List.mem_cons] at h
      cases h with
      | inl heq => subst heq; exact BoxStyle.clampWidth_bounded maxW cls.box
      | inr htail => exact clampNodeWidthsList_usedClasses_bounded maxW lbl st htail
    | .disclosurePanel _ cls cs, st, h => by
      simp only [clampNodeWidths, Html401NodeF.usedClasses, List.mem_cons] at h
      cases h with
      | inl heq => subst heq; exact BoxStyle.clampWidth_bounded maxW cls.box
      | inr htail => exact clampNodeWidthsList_usedClasses_bounded maxW cs st htail
    | .tabTrigger _ _ _ _ cls lbl, st, h => by
      simp only [clampNodeWidths, Html401NodeF.usedClasses, List.mem_cons] at h
      cases h with
      | inl heq => subst heq; exact BoxStyle.clampWidth_bounded maxW cls.box
      | inr htail => exact clampNodeWidthsList_usedClasses_bounded maxW lbl st htail
    | .tabPanel _ _ cls cs, st, h => by
      simp only [clampNodeWidths, Html401NodeF.usedClasses, List.mem_cons] at h
      cases h with
      | inl heq => subst heq; exact BoxStyle.clampWidth_bounded maxW cls.box
      | inr htail => exact clampNodeWidthsList_usedClasses_bounded maxW cs st htail

  private theorem clampNodeWidthsList_usedClasses_bounded (maxW : Nat) :
      ∀ (ns : List PreHtml401Node) (st : Style2000),
        st ∈ Html401NodeF.usedClassesList (clampNodeWidthsList maxW ns) →
        st.box.widthBounded maxW
    | [], _, h => nomatch h
    | n :: ns, st, h => by
      simp only [clampNodeWidthsList, Html401NodeF.usedClassesList, List.mem_append] at h
      cases h with
      | inl h1 => exact clampNodeWidths_usedClasses_bounded maxW n st h1
      | inr h2 => exact clampNodeWidthsList_usedClasses_bounded maxW ns st h2

  private theorem clampRowWidths_usedClasses_bounded (maxW : Nat) :
      ∀ (r : PreHtml401Row) (st : Style2000),
        st ∈ (clampRowWidths maxW r).usedClasses → st.box.widthBounded maxW
    | .mk cells, st, h => clampCellWidthsList_usedClasses_bounded maxW _ _ cells st h

  private theorem clampRowWidthsList_usedClasses_bounded (maxW : Nat) :
      ∀ (rs : List PreHtml401Row) (st : Style2000),
        st ∈ Html401RowF.usedClassesList (clampRowWidthsList maxW rs) →
        st.box.widthBounded maxW
    | [], _, h => nomatch h
    | r :: rs, st, h => by
      simp only [clampRowWidthsList, Html401RowF.usedClassesList, List.mem_append] at h
      cases h with
      | inl h1 => exact clampRowWidths_usedClasses_bounded maxW r st h1
      | inr h2 => exact clampRowWidthsList_usedClasses_bounded maxW rs st h2

  private theorem clampCellWidths_usedClasses_bounded (maxW total defaultNoneW : Nat) :
      ∀ (c : PreHtml401Cell) (st : Style2000),
        st ∈ (clampCellWidths maxW total defaultNoneW c).usedClasses →
        st.box.widthBounded maxW
    | .mk _ cls _ _ _ _ _ body, st, h => by
      simp only [clampCellWidths, Html401CellF.usedClasses, List.mem_cons] at h
      cases h with
      | inl heq => subst heq; exact BoxStyle.clampWidth_bounded maxW cls.box
      | inr htail =>
        exact BoxStyle.widthBounded_mono (Nat.min_le_left maxW _)
          (clampNodeWidthsList_usedClasses_bounded _ body st htail)

  private theorem clampCellWidthsList_usedClasses_bounded (maxW total defaultNoneW : Nat) :
      ∀ (cs : List PreHtml401Cell) (st : Style2000),
        st ∈ Html401CellF.usedClassesList (clampCellWidthsList maxW total defaultNoneW cs) →
        st.box.widthBounded maxW
    | [], _, h => nomatch h
    | c :: cs, st, h => by
      simp only [clampCellWidthsList, Html401CellF.usedClassesList, List.mem_append] at h
      cases h with
      | inl h1 => exact clampCellWidths_usedClasses_bounded maxW total defaultNoneW c st h1
      | inr h2 => exact clampCellWidthsList_usedClasses_bounded maxW total defaultNoneW cs st h2
end

mutual
  private theorem pruneNode_usedClasses_subset :
      ∀ (n : PreHtml401Node) (st : Style2000),
        st ∈ Html401NodeF.usedClassesList (pruneNode n) → st ∈ n.usedClasses
    | .text _, _, h => nomatch h
    | .br, _, h => nomatch h
    | .hr _, _, h => by simpa [pruneNode, Html401NodeF.usedClassesList] using h
    | .container tag cls attrs cs, st, h => by
      unfold pruneNode at h
      cases hcs : pruneNodes cs with
      | nil =>
        rw [hcs] at h; dsimp only at h
        split at h
        · nomatch h
        · simp only [Html401NodeF.usedClassesList, Html401NodeF.usedClasses, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at h
          subst h; exact List.Mem.head _
      | cons x xs =>
        rw [hcs] at h
        cases xs with
        | nil =>
          dsimp only at h
          split at h
          · simp only [Html401NodeF.usedClassesList, List.append_nil] at h
            have hmem : st ∈ Html401NodeF.usedClassesList (pruneNodes cs) := by
              rw [hcs]; simp [Html401NodeF.usedClassesList, h]
            exact List.Mem.tail cls (pruneNodes_usedClasses_subset cs st hmem)
          · simp only [Html401NodeF.usedClassesList, Html401NodeF.usedClasses, List.append_nil, List.mem_cons] at h
            cases h with
            | inl heq => subst heq; exact List.Mem.head _
            | inr htail =>
              have hmem : st ∈ Html401NodeF.usedClassesList (pruneNodes cs) := by
                rw [hcs]; simp [Html401NodeF.usedClassesList, htail]
              exact List.Mem.tail cls (pruneNodes_usedClasses_subset cs st hmem)
        | cons y ys =>
          simp only [Html401NodeF.usedClassesList, Html401NodeF.usedClasses, List.append_nil, List.mem_cons] at h
          cases h with
          | inl heq => subst heq; exact List.Mem.head _
          | inr htail =>
            have hmem : st ∈ Html401NodeF.usedClassesList (pruneNodes cs) := by
              rw [hcs]; exact htail
            exact List.Mem.tail cls (pruneNodes_usedClasses_subset cs st hmem)
    | .link _ _ cls cs, st, h => by
      simp only [pruneNode, Html401NodeF.usedClassesList, Html401NodeF.usedClasses, List.append_nil, List.mem_cons] at h ⊢
      cases h with
      | inl heq => exact Or.inl heq
      | inr htail => exact Or.inr (pruneNodes_usedClasses_subset cs st htail)
    | .form _ _ _ cls cs, st, h => by
      simp only [pruneNode, Html401NodeF.usedClassesList, Html401NodeF.usedClasses, List.append_nil, List.mem_cons] at h ⊢
      cases h with
      | inl heq => exact Or.inl heq
      | inr htail => exact Or.inr (pruneNodes_usedClasses_subset cs st htail)
    | .button _ _ cls cs, st, h => by
      simp only [pruneNode, Html401NodeF.usedClassesList, Html401NodeF.usedClasses, List.append_nil, List.mem_cons] at h ⊢
      cases h with
      | inl heq => exact Or.inl heq
      | inr htail => exact Or.inr (pruneNodes_usedClasses_subset cs st htail)
    | .actionButton _ _ cls cs, st, h => by
      simp only [pruneNode, Html401NodeF.usedClassesList, Html401NodeF.usedClasses, List.append_nil, List.mem_cons] at h ⊢
      cases h with
      | inl heq => exact Or.inl heq
      | inr htail => exact Or.inr (pruneNodes_usedClasses_subset cs st htail)
    | .img _ _ _ _ _ _, _, h => by simpa [pruneNode, Html401NodeF.usedClassesList] using h
    | .input _ _ _ _ _ _, _, h => by simpa [pruneNode, Html401NodeF.usedClassesList] using h
    | .table cls _ _ _ _ _ _ rows, st, h => by
      simp only [pruneNode, Html401NodeF.usedClassesList, Html401NodeF.usedClasses, List.append_nil, List.mem_cons] at h ⊢
      cases h with
      | inl heq => exact Or.inl heq
      | inr htail => exact Or.inr (pruneRows_usedClasses_subset rows st htail)
    | .disclosureTrigger _ _ cls lbl, st, h => by
      simp only [pruneNode, Html401NodeF.usedClassesList, Html401NodeF.usedClasses, List.append_nil, List.mem_cons] at h ⊢
      cases h with
      | inl heq => exact Or.inl heq
      | inr htail => exact Or.inr (pruneNodes_usedClasses_subset lbl st htail)
    | .disclosurePanel _ cls cs, st, h => by
      simp only [pruneNode, Html401NodeF.usedClassesList, Html401NodeF.usedClasses, List.append_nil, List.mem_cons] at h ⊢
      cases h with
      | inl heq => exact Or.inl heq
      | inr htail => exact Or.inr (pruneNodes_usedClasses_subset cs st htail)
    | .tabTrigger _ _ _ _ cls lbl, st, h => by
      simp only [pruneNode, Html401NodeF.usedClassesList, Html401NodeF.usedClasses, List.append_nil, List.mem_cons] at h ⊢
      cases h with
      | inl heq => exact Or.inl heq
      | inr htail => exact Or.inr (pruneNodes_usedClasses_subset lbl st htail)
    | .tabPanel _ _ cls cs, st, h => by
      simp only [pruneNode, Html401NodeF.usedClassesList, Html401NodeF.usedClasses, List.append_nil, List.mem_cons] at h ⊢
      cases h with
      | inl heq => exact Or.inl heq
      | inr htail => exact Or.inr (pruneNodes_usedClasses_subset cs st htail)

  private theorem pruneNodes_usedClasses_subset :
      ∀ (ns : List PreHtml401Node) (st : Style2000),
        st ∈ Html401NodeF.usedClassesList (pruneNodes ns) → st ∈ Html401NodeF.usedClassesList ns
    | [], _, h => nomatch h
    | n :: ns, st, h => by
      have happ : ∀ (xs ys : List PreHtml401Node),
          Html401NodeF.usedClassesList (xs ++ ys) =
            Html401NodeF.usedClassesList xs ++ Html401NodeF.usedClassesList ys := by
        intro xs ys
        induction xs with
        | nil => rfl
        | cons x xs ih => simp [Html401NodeF.usedClassesList, ih, List.append_assoc]
      simp only [pruneNodes, happ, Html401NodeF.usedClassesList, List.mem_append] at h ⊢
      cases h with
      | inl h1 => exact Or.inl (pruneNode_usedClasses_subset n st h1)
      | inr h2 => exact Or.inr (pruneNodes_usedClasses_subset ns st h2)

  private theorem pruneRow_usedClasses_subset :
      ∀ (r : PreHtml401Row) (st : Style2000),
        st ∈ (pruneRow r).usedClasses → st ∈ r.usedClasses
    | .mk cells, st, h => pruneCells_usedClasses_subset cells st h

  private theorem pruneRows_usedClasses_subset :
      ∀ (rs : List PreHtml401Row) (st : Style2000),
        st ∈ Html401RowF.usedClassesList (pruneRows rs) → st ∈ Html401RowF.usedClassesList rs
    | [], _, h => nomatch h
    | r :: rs, st, h => by
      simp only [pruneRows, Html401RowF.usedClassesList, List.mem_append] at h ⊢
      cases h with
      | inl h1 => exact Or.inl (pruneRow_usedClasses_subset r st h1)
      | inr h2 => exact Or.inr (pruneRows_usedClasses_subset rs st h2)

  private theorem pruneCell_usedClasses_subset :
      ∀ (c : PreHtml401Cell) (st : Style2000),
        st ∈ (pruneCell c).usedClasses → st ∈ c.usedClasses
    | .mk _ cls _ _ _ _ _ body, st, h => by
      simp only [pruneCell, Html401CellF.usedClasses, List.mem_cons] at h ⊢
      cases h with
      | inl heq => exact Or.inl heq
      | inr htail => exact Or.inr (pruneNodes_usedClasses_subset body st htail)

  private theorem pruneCells_usedClasses_subset :
      ∀ (cs : List PreHtml401Cell) (st : Style2000),
        st ∈ Html401CellF.usedClassesList (pruneCells cs) → st ∈ Html401CellF.usedClassesList cs
    | [], _, h => nomatch h
    | c :: cs, st, h => by
      simp only [pruneCells, Html401CellF.usedClassesList, List.mem_append] at h ⊢
      cases h with
      | inl h1 => exact Or.inl (pruneCell_usedClasses_subset c st h1)
      | inr h2 => exact Or.inr (pruneCells_usedClasses_subset cs st h2)
end

/--
Theorem 10b (Viewport Width Safety - CSS1 Sheet): Every CSS1 rule emitted by `compile doc` has
its `.sized` pixel width provably bounded by `max doc.viewportWidth 320`.
-/
theorem compile_widths_bounded (doc : ModernDoc) (st : Style2000)
    (h : st ∈ (compile doc).sheet.toList) :
    st.box.widthBounded (max doc.viewportWidth 320) := by
  unfold compile internDoc lowerDoc prunePreDoc clampPreDocWidths at h
  dsimp only at h
  have hmem := pruneNodes_usedClasses_subset _ st ((mem_dedupList _ st).mp h)
  exact clampNodeWidthsList_usedClasses_bounded (max doc.viewportWidth 320) _ st hmem

/-! ### Full-AST Viewport Width Bounding Proofs (`<table>`, `<img>`, `<td>`, and Row Sums) -/

mutual
  private theorem allWidthsBounded_mono {C W : Type} {w₁ w₂ : Nat} (hle : w₁ ≤ w₂) :
      ∀ (n : Html401NodeF C W), n.allWidthsBounded w₁ → n.allWidthsBounded w₂
    | .text _, _ => trivial
    | .br, _ => trivial
    | .hr _, _ => trivial
    | .container _ _ _ cs, h => allWidthsBoundedList_mono hle cs h
    | .link _ _ _ cs, h => allWidthsBoundedList_mono hle cs h
    | .form _ _ _ _ cs, h => allWidthsBoundedList_mono hle cs h
    | .button _ _ _ cs, h => allWidthsBoundedList_mono hle cs h
    | .actionButton _ _ _ cs, h => allWidthsBoundedList_mono hle cs h
    | .img _ _ _ _ _ _, h => fun pw hp => Nat.le_trans (h pw hp) hle
    | .input _ _ _ _ _ _, _ => trivial
    | .table _ _ _ _ _ _ _ rows, ⟨hw, hrows⟩ =>
      ⟨fun w hpw => Nat.le_trans (hw w hpw) hle, rowAllWidthsBoundedList_mono hle rows hrows⟩
    | .disclosureTrigger _ _ _ lbl, h => allWidthsBoundedList_mono hle lbl h
    | .disclosurePanel _ _ cs, h => allWidthsBoundedList_mono hle cs h
    | .tabTrigger _ _ _ _ _ lbl, h => allWidthsBoundedList_mono hle lbl h
    | .tabPanel _ _ _ cs, h => allWidthsBoundedList_mono hle cs h

  private theorem allWidthsBoundedList_mono {C W : Type} {w₁ w₂ : Nat} (hle : w₁ ≤ w₂) :
      ∀ (ns : List (Html401NodeF C W)),
        Html401NodeF.allWidthsBoundedList w₁ ns → Html401NodeF.allWidthsBoundedList w₂ ns
    | [], _ => trivial
    | n :: ns, ⟨hn, hns⟩ =>
      ⟨allWidthsBounded_mono hle n hn, allWidthsBoundedList_mono hle ns hns⟩

  private theorem rowAllWidthsBounded_mono {C W : Type} {w₁ w₂ : Nat} (hle : w₁ ≤ w₂) :
      ∀ (r : Html401RowF C W), r.allWidthsBounded w₁ → r.allWidthsBounded w₂
    | .mk cells, ⟨hsum, hcells⟩ =>
      ⟨Nat.le_trans hsum hle, cellAllWidthsBoundedList_mono hle cells hcells⟩

  private theorem rowAllWidthsBoundedList_mono {C W : Type} {w₁ w₂ : Nat} (hle : w₁ ≤ w₂) :
      ∀ (rs : List (Html401RowF C W)),
        Html401RowF.allWidthsBoundedList w₁ rs → Html401RowF.allWidthsBoundedList w₂ rs
    | [], _ => trivial
    | r :: rs, ⟨hr, hrs⟩ =>
      ⟨rowAllWidthsBounded_mono hle r hr, rowAllWidthsBoundedList_mono hle rs hrs⟩

  private theorem cellAllWidthsBounded_mono {C W : Type} {w₁ w₂ : Nat} (hle : w₁ ≤ w₂) :
      ∀ (c : Html401CellF C W), c.allWidthsBounded w₁ → c.allWidthsBounded w₂
    | .mk _ _ _ _ _ _ _ body, ⟨hw, hbody⟩ =>
      ⟨fun w hpw => Nat.le_trans (hw w hpw) hle, allWidthsBoundedList_mono hle body hbody⟩

  private theorem cellAllWidthsBoundedList_mono {C W : Type} {w₁ w₂ : Nat} (hle : w₁ ≤ w₂) :
      ∀ (cs : List (Html401CellF C W)),
        Html401CellF.allWidthsBoundedList w₁ cs → Html401CellF.allWidthsBoundedList w₂ cs
    | [], _ => trivial
    | c :: cs, ⟨hc, hcs⟩ =>
      ⟨cellAllWidthsBounded_mono hle c hc, cellAllWidthsBoundedList_mono hle cs hcs⟩
end

private theorem nat_div_add_div_le (a b d : Nat) (hd : 0 < d) :
    a / d + b / d ≤ (a + b) / d := by
  have h1 : d * (a / d) ≤ a := Nat.mul_div_le a d
  have h2 : d * (b / d) ≤ b := Nat.mul_div_le b d
  have h3 : d * (a / d + b / d) ≤ a + b := by
    rw [Nat.mul_add]
    exact Nat.add_le_add h1 h2
  exact (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; exact h3)

private theorem scaleCellWidth_le (maxW total : Nat) (wp : Option Nat) :
    ∀ w, scaleCellWidth maxW total wp = some w → w ≤ maxW := by
  intro w hw
  cases wp with
  | none => simp [scaleCellWidth] at hw
  | some w0 =>
    unfold scaleCellWidth at hw
    dsimp only at hw
    split at hw <;> (injection hw with heq; subst heq; exact Nat.min_le_right _ _)

private theorem explicitWidthSum_clampCellWidthsList_scaled (maxW total defaultNoneW : Nat)
    (ht : maxW < total) :
    ∀ (cs : List PreHtml401Cell),
      Html401CellF.explicitWidthSum (clampCellWidthsList maxW total defaultNoneW cs) ≤
        (Html401CellF.explicitWidthSum cs * maxW) / total
  | [] => Nat.zero_le _
  | .mk col cls wp wpct ha va nw body :: rest => by
    simp only [clampCellWidthsList, clampCellWidths, Html401CellF.explicitWidthSum]
    have ih := explicitWidthSum_clampCellWidthsList_scaled maxW total defaultNoneW ht rest
    have hgt : total > maxW := ht
    have hpos : 0 < total := by omega
    cases wp with
    | none =>
      simp only [scaleCellWidth, Option.getD_none, Nat.zero_add]
      exact ih
    | some w =>
      simp only [scaleCellWidth, hgt, ↓reduceIte, Option.getD_some]
      have hterm : min ((w * maxW) / total) maxW ≤ (w * maxW) / total := Nat.min_le_left _ _
      have hstep :
          min ((w * maxW) / total) maxW +
            Html401CellF.explicitWidthSum (clampCellWidthsList maxW total defaultNoneW rest) ≤
          (w * maxW) / total + (Html401CellF.explicitWidthSum rest * maxW) / total :=
        Nat.add_le_add hterm ih
      have hdiv := nat_div_add_div_le (w * maxW) (Html401CellF.explicitWidthSum rest * maxW) total hpos
      rw [← Nat.add_mul] at hdiv
      exact Nat.le_trans hstep hdiv

private theorem explicitWidthSum_clampCellWidthsList_unscaled (maxW total defaultNoneW : Nat)
    (hle : ¬ total > maxW) :
    ∀ (cs : List PreHtml401Cell),
      Html401CellF.explicitWidthSum (clampCellWidthsList maxW total defaultNoneW cs) ≤
        Html401CellF.explicitWidthSum cs
  | [] => Nat.le_refl 0
  | .mk col cls wp wpct ha va nw body :: rest => by
    simp only [clampCellWidthsList, clampCellWidths, Html401CellF.explicitWidthSum]
    have ih := explicitWidthSum_clampCellWidthsList_unscaled maxW total defaultNoneW hle rest
    cases wp with
    | none =>
      simp only [scaleCellWidth, Option.getD_none, Nat.zero_add]
      exact ih
    | some w =>
      simp only [scaleCellWidth, hle, ↓reduceIte, Option.getD_some]
      exact Nat.add_le_add (Nat.min_le_left w maxW) ih

private theorem explicitWidthSum_clampRowWidths (maxW : Nat) (cells : List PreHtml401Cell) :
    let total := Html401CellF.explicitWidthSum cells
    let noneCount := countNoneWidthCells cells
    let remW := maxW - min maxW total
    let defaultNoneW :=
      if cells.length ≤ 1 then maxW
      else min maxW (max 120 (remW / max 1 noneCount))
    Html401CellF.explicitWidthSum (clampCellWidthsList maxW total defaultNoneW cells) ≤ maxW := by
  dsimp only
  by_cases hgt : Html401CellF.explicitWidthSum cells > maxW
  · have hpos : 0 < Html401CellF.explicitWidthSum cells := by omega
    have h1 := explicitWidthSum_clampCellWidthsList_scaled maxW (Html401CellF.explicitWidthSum cells)
      (if cells.length ≤ 1 then maxW else min maxW (max 120 ((maxW - min maxW (Html401CellF.explicitWidthSum cells)) / max 1 (countNoneWidthCells cells))))
      hgt cells
    rw [Nat.mul_div_cancel_left maxW hpos] at h1
    exact h1
  · have h1 := explicitWidthSum_clampCellWidthsList_unscaled maxW (Html401CellF.explicitWidthSum cells)
      (if cells.length ≤ 1 then maxW else min maxW (max 120 ((maxW - min maxW (Html401CellF.explicitWidthSum cells)) / max 1 (countNoneWidthCells cells))))
      hgt cells
    omega

mutual
  private theorem clampNodeWidths_allWidthsBounded (maxW : Nat) :
      ∀ (n : PreHtml401Node), (clampNodeWidths maxW n).allWidthsBounded maxW
    | .text _ => trivial
    | .br => trivial
    | .hr _ => trivial
    | .container _ cls _ cs => by
      simp only [clampNodeWidths, Html401NodeF.allWidthsBounded]
      have hle : (match (clampStyleWidth maxW cls).box with
          | .sized (some w) _ _ => if w > 0 then min w maxW else maxW
          | _ => maxW) ≤ maxW := by
        cases (clampStyleWidth maxW cls).box with
        | sized w _ _ =>
          cases w with
          | none => exact Nat.le_refl _
          | some px => dsimp only; split; exact Nat.min_le_right _ _; exact Nat.le_refl _
        | framed _ _ _ _ => exact Nat.le_refl _
      exact allWidthsBoundedList_mono hle _ (clampNodeWidthsList_allWidthsBounded _ cs)
    | .link _ _ _ cs => clampNodeWidthsList_allWidthsBounded maxW cs
    | .form _ _ _ _ cs => clampNodeWidthsList_allWidthsBounded maxW cs
    | .button _ _ _ cs => clampNodeWidthsList_allWidthsBounded maxW cs
    | .actionButton _ _ _ cs => clampNodeWidthsList_allWidthsBounded maxW cs
    | .img _ _ _ w h _ => by
      simp only [clampNodeWidths, Html401NodeF.allWidthsBounded]
      exact scaleImgDims_bounded maxW w h
    | .input _ _ _ _ _ _ => trivial
    | .table _ _ _ _ _ _ wpx rows => by
      simp only [clampNodeWidths, Html401NodeF.allWidthsBounded]
      constructor
      · intro w hw
        cases wpx with
        | none => simp at hw
        | some px =>
          dsimp only [Option.map] at hw
          injection hw with heq
          subst heq
          exact Nat.min_le_right px maxW
      · have hle : (match wpx.map (fun w => min w maxW) with
            | some w => if w > 0 then w else maxW
            | none => maxW) ≤ maxW := by
          cases wpx with
          | none => exact Nat.le_refl _
          | some px =>
            dsimp only [Option.map]
            split
            · exact Nat.min_le_right _ _
            · exact Nat.le_refl _
        exact rowAllWidthsBoundedList_mono hle _ (clampRowWidthsList_allWidthsBounded _ rows)
    | .disclosureTrigger _ _ _ lbl => clampNodeWidthsList_allWidthsBounded maxW lbl
    | .disclosurePanel _ _ cs => clampNodeWidthsList_allWidthsBounded maxW cs
    | .tabTrigger _ _ _ _ _ lbl => clampNodeWidthsList_allWidthsBounded maxW lbl
    | .tabPanel _ _ _ cs => clampNodeWidthsList_allWidthsBounded maxW cs

  private theorem clampNodeWidthsList_allWidthsBounded (maxW : Nat) :
      ∀ (ns : List PreHtml401Node),
        Html401NodeF.allWidthsBoundedList maxW (clampNodeWidthsList maxW ns)
    | [] => trivial
    | n :: ns =>
      ⟨clampNodeWidths_allWidthsBounded maxW n, clampNodeWidthsList_allWidthsBounded maxW ns⟩

  private theorem clampRowWidths_allWidthsBounded (maxW : Nat) :
      ∀ (r : PreHtml401Row), (clampRowWidths maxW r).allWidthsBounded maxW
    | .mk cells =>
      ⟨explicitWidthSum_clampRowWidths maxW cells, clampCellWidthsList_allWidthsBounded maxW _ _ cells⟩

  private theorem clampRowWidthsList_allWidthsBounded (maxW : Nat) :
      ∀ (rs : List PreHtml401Row),
        Html401RowF.allWidthsBoundedList maxW (clampRowWidthsList maxW rs)
    | [] => trivial
    | r :: rs =>
      ⟨clampRowWidths_allWidthsBounded maxW r, clampRowWidthsList_allWidthsBounded maxW rs⟩

  private theorem clampCellWidths_allWidthsBounded (maxW total defaultNoneW : Nat) :
      ∀ (c : PreHtml401Cell),
        (clampCellWidths maxW total defaultNoneW c).allWidthsBounded maxW
    | .mk _ _ wp _ _ _ _ body =>
      ⟨ scaleCellWidth_le maxW total wp
      , allWidthsBoundedList_mono (Nat.min_le_left maxW _) _
          (clampNodeWidthsList_allWidthsBounded _ body) ⟩

  private theorem clampCellWidthsList_allWidthsBounded (maxW total defaultNoneW : Nat) :
      ∀ (cs : List PreHtml401Cell),
        Html401CellF.allWidthsBoundedList maxW (clampCellWidthsList maxW total defaultNoneW cs)
    | [] => trivial
    | c :: cs =>
      ⟨ clampCellWidths_allWidthsBounded maxW total defaultNoneW c
      , clampCellWidthsList_allWidthsBounded maxW total defaultNoneW cs ⟩
end

private theorem allWidthsBoundedList_append {C W : Type} (maxW : Nat)
    {xs ys : List (Html401NodeF C W)}
    (hx : Html401NodeF.allWidthsBoundedList maxW xs)
    (hy : Html401NodeF.allWidthsBoundedList maxW ys) :
    Html401NodeF.allWidthsBoundedList maxW (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons x xs ih => exact ⟨hx.1, ih hx.2⟩

private theorem explicitWidthSum_pruneCells :
    ∀ (cs : List PreHtml401Cell),
      Html401CellF.explicitWidthSum (pruneCells cs) = Html401CellF.explicitWidthSum cs
  | [] => rfl
  | .mk _ _ _ _ _ _ _ _ :: rest => by
    simp only [pruneCells, pruneCell, Html401CellF.explicitWidthSum]
    rw [explicitWidthSum_pruneCells rest]

mutual
  private theorem pruneNode_allWidthsBounded (maxW : Nat) :
      ∀ (n : PreHtml401Node), n.allWidthsBounded maxW →
        Html401NodeF.allWidthsBoundedList maxW (pruneNode n)
    | .text _, _ => ⟨trivial, trivial⟩
    | .br, _ => ⟨trivial, trivial⟩
    | .hr _, _ => ⟨trivial, trivial⟩
    | .container tag cls attrs cs, h => by
      unfold pruneNode
      have hcs := pruneNodes_allWidthsBounded maxW cs h
      cases hEq : pruneNodes cs with
      | nil =>
        split
        · trivial
        · exact ⟨trivial, trivial⟩
      | cons x xs =>
        rw [hEq] at hcs
        cases xs with
        | nil =>
          dsimp only
          split
          · exact ⟨hcs.1, trivial⟩
          · exact ⟨hcs, trivial⟩
        | cons y ys => exact ⟨hcs, trivial⟩
    | .link _ _ _ cs, h => ⟨pruneNodes_allWidthsBounded maxW cs h, trivial⟩
    | .form _ _ _ _ cs, h => ⟨pruneNodes_allWidthsBounded maxW cs h, trivial⟩
    | .button _ _ _ cs, h => ⟨pruneNodes_allWidthsBounded maxW cs h, trivial⟩
    | .actionButton _ _ _ cs, h => ⟨pruneNodes_allWidthsBounded maxW cs h, trivial⟩
    | .img _ _ _ _ _ _, h => ⟨h, trivial⟩
    | .input _ _ _ _ _ _, _ => ⟨trivial, trivial⟩
    | .table _ _ _ _ _ _ _ rows, ⟨hw, hrows⟩ =>
      ⟨⟨hw, pruneRows_allWidthsBounded maxW rows hrows⟩, trivial⟩
    | .disclosureTrigger _ _ _ lbl, h => ⟨pruneNodes_allWidthsBounded maxW lbl h, trivial⟩
    | .disclosurePanel _ _ cs, h => ⟨pruneNodes_allWidthsBounded maxW cs h, trivial⟩
    | .tabTrigger _ _ _ _ _ lbl, h => ⟨pruneNodes_allWidthsBounded maxW lbl h, trivial⟩
    | .tabPanel _ _ _ cs, h => ⟨pruneNodes_allWidthsBounded maxW cs h, trivial⟩

  private theorem pruneNodes_allWidthsBounded (maxW : Nat) :
      ∀ (ns : List PreHtml401Node),
        Html401NodeF.allWidthsBoundedList maxW ns →
        Html401NodeF.allWidthsBoundedList maxW (pruneNodes ns)
    | [], _ => trivial
    | n :: ns, ⟨hn, hns⟩ =>
      allWidthsBoundedList_append maxW (pruneNode_allWidthsBounded maxW n hn)
        (pruneNodes_allWidthsBounded maxW ns hns)

  private theorem pruneRow_allWidthsBounded (maxW : Nat) :
      ∀ (r : PreHtml401Row), r.allWidthsBounded maxW → (pruneRow r).allWidthsBounded maxW
    | .mk cells, ⟨hsum, hcells⟩ => by
      refine ⟨?_, pruneCells_allWidthsBounded maxW cells hcells⟩
      rw [explicitWidthSum_pruneCells]
      exact hsum

  private theorem pruneRows_allWidthsBounded (maxW : Nat) :
      ∀ (rs : List PreHtml401Row),
        Html401RowF.allWidthsBoundedList maxW rs →
        Html401RowF.allWidthsBoundedList maxW (pruneRows rs)
    | [], _ => trivial
    | r :: rs, ⟨hr, hrs⟩ =>
      ⟨pruneRow_allWidthsBounded maxW r hr, pruneRows_allWidthsBounded maxW rs hrs⟩

  private theorem pruneCell_allWidthsBounded (maxW : Nat) :
      ∀ (c : PreHtml401Cell), c.allWidthsBounded maxW → (pruneCell c).allWidthsBounded maxW
    | .mk _ _ _ _ _ _ _ body, ⟨hw, hbody⟩ => ⟨hw, pruneNodes_allWidthsBounded maxW body hbody⟩

  private theorem pruneCells_allWidthsBounded (maxW : Nat) :
      ∀ (cs : List PreHtml401Cell),
        Html401CellF.allWidthsBoundedList maxW cs →
        Html401CellF.allWidthsBoundedList maxW (pruneCells cs)
    | [], _ => trivial
    | c :: cs, ⟨hc, hcs⟩ =>
      ⟨pruneCell_allWidthsBounded maxW c hc, pruneCells_allWidthsBounded maxW cs hcs⟩
end

/--
Theorem 10b' (Full-AST Viewport Width Safety): Every `<table>`, `<img>`, `<td>`, and
table row explicit-width sum in `(compile doc).body` is provably bounded by
`max doc.viewportWidth 320`.
-/
theorem compile_all_widths_bounded (doc : ModernDoc) :
    Html401NodeF.allWidthsBoundedList (max doc.viewportWidth 320) (compile doc).body := by
  unfold compile internDoc lowerDoc prunePreDoc clampPreDocWidths
  dsimp only
  apply Html401NodeF.allWidthsBoundedList_resolve
  apply pruneNodes_allWidthsBounded
  exact clampNodeWidthsList_allWidthsBounded (max doc.viewportWidth 320) _

/--
Theorem 10c (CSS1 Background-Image Safety): Every CSS1 `background-image: url("...")`
in `(compile doc).sheet` is provably safe (`sanitizeUrl`), strictly 7-bit US-ASCII,
and contains zero CSS breakout characters (`"`, `)`, `;`).
-/
theorem compile_bgImages_safe (doc : ModernDoc) (st : Style2000) (img : SafeCssUrl)
    (_h : st ∈ (compile doc).sheet.toList) (_himg : st.bgImage = some img) :
    sanitizeUrl img.val = some img.val ∧
    isAsciiString img.val ∧
    ∀ c ∈ img.val.toList, c ≠ '"' ∧ c ≠ ')' ∧ c ≠ ';' :=
  ⟨sanitizeCssUrl_safe img.property,
   sanitizeCssUrl_isAscii img.property,
   sanitizeCssUrl_no_breakout img.property⟩

/-- Theorem 11: Every link in `(compile doc).links` is provably safe and never a `javascript:` URL. -/
theorem compile_no_javascript_links (doc : ModernDoc) (url : String)
    (h : url ∈ (compile doc).links) :
    sanitizeUrl url = some url ∧ ∀ rest : String, url ≠ "javascript:" ++ rest := by
  have hsafe : sanitizeUrl url = some url :=
    Html401NodeF.linksList_safe (compile doc).body url h
  refine ⟨hsafe, ?_⟩
  intro rest heq
  subst heq
  rw [sanitizeUrl_rejects_javascript rest] at hsafe
  contradiction

/--
Theorem 11b (Complete URL Surface Safety): Every URL anywhere in `(compile doc)` —
including `<a>`, `<form action>`, `<button>` proxy actions, and `<img src>` — is provably
safe (`sanitizeUrl u = some u`) and never uses `javascript:`, `vbscript:`, or `data:`.
-/
theorem compile_all_urls_safe (doc : ModernDoc) (url : String)
    (h : url ∈ (compile doc).allUrls) :
    sanitizeUrl url = some url ∧
    (∀ rest : String, url ≠ "javascript:" ++ rest) ∧
    (∀ rest : String, url ≠ "vbscript:" ++ rest) ∧
    (∀ rest : String, url ≠ "data:" ++ rest) := by
  have hsafe : sanitizeUrl url = some url :=
    Html401NodeF.allUrlsList_safe (compile doc).body url h
  refine ⟨hsafe, ?_, ?_, ?_⟩
  · intro rest heq; subst heq; rw [sanitizeUrl_rejects_javascript rest] at hsafe; contradiction
  · intro rest heq; subst heq; rw [sanitizeUrl_rejects_vbscript rest] at hsafe; contradiction
  · intro rest heq; subst heq; rw [sanitizeUrl_rejects_data rest] at hsafe; contradiction

/-! ## 6. Stylesheet & Widget Deduplication Soundness + Transformation Totality -/

/--
Theorem 13: Every class ID in `(compile doc).body` resolves via `(compile doc).sheet`
to the exact Phase 1 `Style2000` (and every widget ID resolves via `microJS.widgets`
to its exact `WidgetSpec`).
-/
theorem compile_stylesheet_sound (doc : ModernDoc) :
    let out := compile doc
    Html401NodeF.mapRefsList
      (fun i => out.sheet[i])
      (fun j => out.microJS.widgets[j])
      out.body = (lowerDoc doc).body := by
  unfold compile internDoc
  dsimp only
  apply Html401NodeF.mapRefsList_resolve
  · intro c hm
    exact (findFinIdx (dedupList (Html401NodeF.usedClassesList (lowerDoc doc).body)) c hm).property
  · intro w hm
    exact (findFinIdx (dedupList (Html401NodeF.usedWidgetsList (lowerDoc doc).body)) w hm).property

mutual
  private theorem collectNodeStats_totalNodes :
      ∀ (n : ModernNode), (collectNodeStats n).totalNodes = n.nodeCount
    | .text _ => rfl
    | .elem d cs => by
      unfold collectNodeStats ModernNode.nodeCount
      cases hdrop : isDroppedElement d with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, TransformStats.add]
        rw [collectNodeListStats_totalNodes cs]

  private theorem collectNodeListStats_totalNodes :
      ∀ (ns : List ModernNode), (collectNodeListStats ns).totalNodes = ModernNode.nodeCountList ns
    | [] => rfl
    | n :: ns => by
      unfold collectNodeListStats ModernNode.nodeCountList
      simp only [TransformStats.add]
      rw [collectNodeStats_totalNodes n, collectNodeListStats_totalNodes ns]
end

/-- Theorem 13b: `collectTransformStats` accounts for 100% of nodes in the input DOM. -/
theorem collectTransformStats_totalNodes (doc : ModernDoc) :
    (collectTransformStats doc).totalNodes = doc.nodeCount :=
  collectNodeListStats_totalNodes doc.body

/-- Theorem 13c: `(compile doc).sheet` contains zero duplicate CSS1 rules. -/
theorem compile_sheet_nodup (doc : ModernDoc) :
    (compile doc).sheet.toList.Nodup :=
  dedupList_nodup _

/-- Theorem 13d: `(compile doc).microJS.widgets` contains zero duplicate widget specs. -/
theorem compile_widgets_nodup (doc : ModernDoc) :
    (compile doc).microJS.widgets.toList.Nodup :=
  dedupList_nodup _

/-! ## 7. Verified Micro-JS ES3 Theorems -/

/-- Theorem 14: Toggling a disclosure widget twice restores the exact DOM state. -/
theorem microjs_toggle_involutive (panelId : Nat) (st : DomState) :
    evalAction (.toggleDisclosure panelId) (evalAction (.toggleDisclosure panelId) st) = st :=
  toggleDisclosure_involutive panelId st

/-- Theorem 15: Toggling widget `i` leaves every other widget `j ≠ i` untouched. -/
theorem microjs_toggle_frame (i j : Nat) (hne : j ≠ i) (st : DomState) :
    evalAction (.toggleDisclosure i) st j = st j :=
  toggleDisclosure_frame i j hne st

/-- Theorem 16: Selecting tab `k` makes only tab `k` visible in its tab group. -/
theorem microjs_tab_exclusive (baseId count : Nat) (active : Fin count) (st : DomState) :
    evalAction (.selectTab baseId count active) st (baseId + active.val) = true ∧
    ∀ j : Nat, j < count → j ≠ active.val →
      evalAction (.selectTab baseId count active) st (baseId + j) = false :=
  selectTab_exclusive baseId count active st

/-- Theorem 16b: Selecting a tab leaves every panel outside `[baseId, baseId + count)` untouched. -/
theorem microjs_tab_frame (baseId count : Nat) (active : Fin count) (otherId : Nat)
    (hout : otherId < baseId ∨ baseId + count ≤ otherId) (st : DomState) :
    evalAction (.selectTab baseId count active) st otherId = st otherId :=
  selectTab_frame baseId count active otherId hout st

/-- Theorem 17a: Emitted Micro-JS ES3 is strictly 7-bit US-ASCII. -/
theorem microjs_es3_isAscii (prog : MicroProgram) :
    isAsciiString (emitMicroJS prog) :=
  emitMicroJS_isAscii prog

/-- Theorem 17b: Emitted Micro-JS ES3 never contains `</` (no `</script>` breakout). -/
theorem microjs_es3_no_breakout (prog : MicroProgram) :
    containsSubstr (emitMicroJS prog) "</" = false :=
  emitMicroJS_no_script_breakout prog

/-- Theorem 17c: Emitted Micro-JS ES3 uses strictly ES3 syntax (no `const `, `let `, `=>`, `eval(`). -/
theorem microjs_es3_only (prog : MicroProgram) :
    containsSubstr (emitMicroJS prog) "const " = false ∧
    containsSubstr (emitMicroJS prog) "let " = false ∧
    containsSubstr (emitMicroJS prog) "=>" = false ∧
    containsSubstr (emitMicroJS prog) "eval(" = false :=
  emitMicroJS_es3_only prog

/-! ## 8. End-to-End 7-bit US-ASCII Output & Tag-Injection Safety -/

private theorem serializeFontFamily_isAscii (f : FontFamily2000) :
    isAsciiString (serializeFontFamily f) := by
  cases f <;> exact isAsciiString_of_bool (by decide)

private theorem serializeHAlign_isAscii (a : HAlign) :
    isAsciiString (serializeHAlign a) := by
  cases a <;> exact isAsciiString_of_bool (by decide)

private theorem serializeVAlign_isAscii (v : VAlign) :
    isAsciiString (serializeVAlign v) := by
  cases v <;> exact isAsciiString_of_bool (by decide)

private theorem serializeTableAlign_isAscii (a : TableAlign) :
    isAsciiString (serializeTableAlign a) := by
  cases a <;> exact isAsciiString_of_bool (by decide)

private theorem serializePx_isAscii (n : Nat) :
    isAsciiString (serializePx n) := by
  unfold serializePx
  split
  · exact isAsciiString_of_bool (by decide)
  · exact isAsciiString_append (natToDec_isAscii n) (isAsciiString_of_bool (by decide))

private theorem serializeEdges_isAscii (e : Edges) :
    isAsciiString (serializeEdges e) := by
  unfold serializeEdges
  split
  · exact serializePx_isAscii _
  · split
    · repeat' (with_reducible apply isAsciiString_append)
      all_goals first | exact serializePx_isAscii _ | exact isAsciiString_of_bool (by decide)
    · repeat' (with_reducible apply isAsciiString_append)
      all_goals first | exact serializePx_isAscii _ | exact isAsciiString_of_bool (by decide)

private theorem serializeBorderSide_isAscii (side : String) (hside : isAsciiString side)
    (px : Nat) (color : RGB) :
    isAsciiString (serializeBorderSide side px color) := by
  unfold serializeBorderSide
  split
  · exact isAsciiString_empty
  · repeat' (with_reducible apply isAsciiString_append)
    all_goals first
      | exact hside
      | exact natToDec_isAscii _
      | exact rgbToCssHex_isAscii _
      | exact isAsciiString_of_bool (by decide)

private theorem serializeBoxStyle_isAscii (b : BoxStyle) :
    isAsciiString (serializeBoxStyle b) := by
  cases b with
  | sized w h m =>
    unfold serializeBoxStyle
    dsimp only
    repeat' (with_reducible apply isAsciiString_append)
    · cases w with
      | none => exact isAsciiString_empty
      | some px =>
        dsimp only
        split
        · repeat' (with_reducible apply isAsciiString_append)
          all_goals first | exact natToDec_isAscii _ | exact isAsciiString_of_bool (by decide)
        · exact isAsciiString_empty
    · cases h with
      | none => exact isAsciiString_empty
      | some px =>
        dsimp only
        split
        · repeat' (with_reducible apply isAsciiString_append)
          all_goals first | exact natToDec_isAscii _ | exact isAsciiString_of_bool (by decide)
        · exact isAsciiString_empty
    · split
      · exact isAsciiString_empty
      · repeat' (with_reducible apply isAsciiString_append)
        all_goals first | exact serializeEdges_isAscii _ | exact isAsciiString_of_bool (by decide)
  | framed p bd bdc m =>
    unfold serializeBoxStyle
    dsimp only
    repeat' (with_reducible apply isAsciiString_append)
    · split
      · exact isAsciiString_empty
      · repeat' (with_reducible apply isAsciiString_append)
        all_goals first | exact serializeEdges_isAscii _ | exact isAsciiString_of_bool (by decide)
    · exact serializeBorderSide_isAscii "top" (isAsciiString_of_bool (by decide)) bd.top bdc.top
    · exact serializeBorderSide_isAscii "right" (isAsciiString_of_bool (by decide)) bd.right bdc.right
    · exact serializeBorderSide_isAscii "bottom" (isAsciiString_of_bool (by decide)) bd.bottom bdc.bottom
    · exact serializeBorderSide_isAscii "left" (isAsciiString_of_bool (by decide)) bd.left bdc.left
    · split
      · exact isAsciiString_empty
      · repeat' (with_reducible apply isAsciiString_append)
        all_goals first | exact serializeEdges_isAscii _ | exact isAsciiString_of_bool (by decide)

private theorem serializeStyleRule_isAscii (idx : Nat) (st : Style2000) :
    isAsciiString (serializeStyleRule idx st) := by
  unfold serializeStyleRule
  dsimp only
  have hff : isAsciiString (if st.fontFamily == .verdana then "" else "font-family:" ++ serializeFontFamily st.fontFamily ++ ";") := by
    split
    · exact isAsciiString_empty
    · repeat' (with_reducible apply isAsciiString_append)
      all_goals first | exact serializeFontFamily_isAscii _ | exact isAsciiString_of_bool (by decide)
  have hbg : isAsciiString (match st.bgColor with
      | some c => "background-color:" ++ rgbToCssHex c ++ ";"
      | none => "") := by
    cases st.bgColor with
    | none => exact isAsciiString_empty
    | some c =>
      repeat' (with_reducible apply isAsciiString_append)
      all_goals first | exact rgbToCssHex_isAscii _ | exact isAsciiString_of_bool (by decide)
  have hbgi : isAsciiString (match st.bgImage with
      | some img => "background-image:url(\"" ++ img.val ++ "\");background-repeat:no-repeat;background-position:center top;"
      | none => "") := by
    cases st.bgImage with
    | none => exact isAsciiString_empty
    | some img =>
      have himg : isAsciiString img.val := sanitizeCssUrl_isAscii img.property
      repeat' (with_reducible apply isAsciiString_append)
      all_goals first | exact himg | exact isAsciiString_of_bool (by decide)
  have hfw : isAsciiString (if st.bold then "font-weight:bold;" else "") := by
    split <;> exact isAsciiString_of_bool (by decide)
  have hfs : isAsciiString (if st.italic then "font-style:italic;" else "") := by
    split <;> exact isAsciiString_of_bool (by decide)
  have htd : isAsciiString (if st.underline then "text-decoration:underline;" else "") := by
    split <;> exact isAsciiString_of_bool (by decide)
  have htt : isAsciiString (if st.uppercase then "text-transform:uppercase;" else "") := by
    split <;> exact isAsciiString_of_bool (by decide)
  have hlh : isAsciiString (match st.lineHeightPct with
      | some pct => "line-height:" ++ natToDec pct ++ "%;"
      | none => "") := by
    cases st.lineHeightPct with
    | none => exact isAsciiString_empty
    | some pct =>
      repeat' (with_reducible apply isAsciiString_append)
      all_goals first | exact natToDec_isAscii _ | exact isAsciiString_of_bool (by decide)
  have hta : isAsciiString (match st.textAlign with | .left => "" | al => "text-align:" ++ serializeHAlign al ++ ";") := by
    cases st.textAlign with
    | left => exact isAsciiString_empty
    | center => exact isAsciiString_of_bool (by decide)
    | right => exact isAsciiString_of_bool (by decide)
  have hws : isAsciiString
      (if st.preformatted then "white-space:pre;"
       else if st.nowrap then "white-space:nowrap;"
       else "") := by
    split
    · exact isAsciiString_of_bool (by decide)
    · split <;> exact isAsciiString_of_bool (by decide)
  have hls : isAsciiString (if st.listStyleNone then "list-style-type:none;" else "") := by
    split <;> exact isAsciiString_of_bool (by decide)
  have hov : isAsciiString (if st.overflowAuto then "overflow:auto;" else "") := by
    split <;> exact isAsciiString_of_bool (by decide)
  have hdisp : isAsciiString
      (if st.displayNone then "display:none;"
       else if st.blockDisplay then "display:block;"
       else if st.inlineDisplay then "display:inline;"
       else "") := by
    split
    · exact isAsciiString_of_bool (by decide)
    · split
      · exact isAsciiString_of_bool (by decide)
      · split <;> exact isAsciiString_of_bool (by decide)
  repeat' (with_reducible apply isAsciiString_append)
  all_goals first
    | exact hff | exact hbg | exact hbgi | exact hfw | exact hfs | exact htd | exact htt | exact hlh | exact hta
    | exact hws | exact hls | exact hov | exact hdisp
    | exact natToDec_isAscii _
    | exact rgbToCssHex_isAscii _
    | exact serializeBoxStyle_isAscii _
    | exact isAsciiString_of_bool (by decide)

private theorem serializeSheetList_isAscii (idx : Nat) (xs : List Style2000) :
    isAsciiString (serializeSheetList idx xs) := by
  induction xs generalizing idx with
  | nil => exact isAsciiString_empty
  | cons st rest ih =>
    simp only [serializeSheetList]
    exact isAsciiString_append (serializeStyleRule_isAscii idx st) (ih (idx + 1))

private theorem baseCssLines_isAscii : isAsciiString (joinLines baseCssLines) := by
  apply isAsciiString_joinLines
  intro s hs
  apply isAsciiString_of_bool
  have hall : baseCssLines.all isAsciiStringBool = true := by decide
  rw [List.all_eq_true] at hall
  exact hall s hs

private theorem serializeTagName_isAscii (t : Html401ContainerTag) :
    isAsciiString (serializeTagName t) := by
  cases t <;> exact isAsciiString_of_bool (by decide)

private theorem serializeInputType_isAscii (t : Html401InputType) :
    isAsciiString (serializeInputType t) := by
  cases t <;> exact isAsciiString_of_bool (by decide)

mutual
  private theorem serializeNode_isAscii {nc nw : Nat} :
      ∀ (n : Html401Node nc nw), isAsciiString (serializeNode n)
    | .text val => by
      simp only [serializeNode]
      exact encodeHtml_isAscii val
    | .br => by
      simp only [serializeNode]
      exact isAsciiString_of_bool (by decide)
    | .hr cls => by
      simp only [serializeNode]
      repeat' (with_reducible apply isAsciiString_append)
      all_goals first | exact natToDec_isAscii _ | exact isAsciiString_of_bool (by decide)
    | .container tag cls attrs cs => by
      simp only [serializeNode]
      have hid : isAsciiString (match attrs.domId with | some s => " id=\"" ++ encodeHtml s ++ "\"" | none => "") := by
        cases attrs.domId with
        | none => exact isAsciiString_empty
        | some s =>
          repeat' (with_reducible apply isAsciiString_append)
          all_goals first | exact encodeHtml_isAscii _ | exact isAsciiString_of_bool (by decide)
      have hname : isAsciiString (match attrs.name with | some s => if s.isEmpty then "" else " name=\"" ++ encodeHtml s ++ "\"" | none => "") := by
        cases attrs.name with
        | none => exact isAsciiString_empty
        | some s =>
          dsimp only
          split
          · exact isAsciiString_empty
          · repeat' (with_reducible apply isAsciiString_append)
            all_goals first | exact encodeHtml_isAscii _ | exact isAsciiString_of_bool (by decide)
      have hval : isAsciiString (match attrs.value with | some s => " value=\"" ++ encodeHtml s ++ "\"" | none => "") := by
        cases attrs.value with
        | none => exact isAsciiString_empty
        | some s =>
          repeat' (with_reducible apply isAsciiString_append)
          all_goals first | exact encodeHtml_isAscii _ | exact isAsciiString_of_bool (by decide)
      have hsel : isAsciiString (if attrs.selected then " selected" else "") := by
        split <;> exact isAsciiString_of_bool (by decide)
      repeat' (with_reducible apply isAsciiString_append)
      all_goals first
        | exact hid | exact hname | exact hval | exact hsel
        | exact serializeTagName_isAscii tag
        | exact natToDec_isAscii _
        | exact serializeNodes_isAscii cs
        | exact isAsciiString_of_bool (by decide)
    | .link href _ cls cs => by
      simp only [serializeNode]
      repeat' (with_reducible apply isAsciiString_append)
      all_goals first
        | exact encodeHtml_isAscii _
        | exact natToDec_isAscii _
        | exact serializeNodes_isAscii cs
        | exact isAsciiString_of_bool (by decide)
    | .form act _ meth cls cs => by
      simp only [serializeNode]
      have hmeth : isAsciiString (serializeFormMethod meth) := by
        cases meth <;> exact isAsciiString_of_bool (by decide)
      repeat' (with_reducible apply isAsciiString_append)
      all_goals first
        | exact hmeth
        | exact encodeHtml_isAscii _
        | exact natToDec_isAscii _
        | exact serializeNodes_isAscii cs
        | exact isAsciiString_of_bool (by decide)
    | .button ty name cls cs => by
      simp only [serializeNode]
      have hty : isAsciiString (serializeButtonType ty) := by
        cases ty <;> exact isAsciiString_of_bool (by decide)
      have hnm : isAsciiString (if name.isEmpty then "" else " name=\"" ++ encodeHtml name ++ "\"") := by
        split
        · exact isAsciiString_empty
        · repeat' (with_reducible apply isAsciiString_append)
          all_goals first | exact encodeHtml_isAscii _ | exact isAsciiString_of_bool (by decide)
      repeat' (with_reducible apply isAsciiString_append)
      all_goals first
        | exact hty | exact hnm
        | exact natToDec_isAscii _
        | exact serializeNodes_isAscii cs
        | exact isAsciiString_of_bool (by decide)
    | .actionButton href _ cls cs => by
      simp only [serializeNode]
      repeat' (with_reducible apply isAsciiString_append)
      all_goals first
        | exact encodeHtml_isAscii _
        | exact natToDec_isAscii _
        | exact serializeNodes_isAscii cs
        | exact isAsciiString_of_bool (by decide)
    | .img src _ alt w h cls => by
      simp only [serializeNode]
      have hw : isAsciiString (match w with | some n => " width=\"" ++ natToDec n ++ "\"" | none => "") := by
        cases w with
        | none => exact isAsciiString_empty
        | some n =>
          repeat' (with_reducible apply isAsciiString_append)
          all_goals first | exact natToDec_isAscii _ | exact isAsciiString_of_bool (by decide)
      have hh : isAsciiString (match h with | some n => " height=\"" ++ natToDec n ++ "\"" | none => "") := by
        cases h with
        | none => exact isAsciiString_empty
        | some n =>
          repeat' (with_reducible apply isAsciiString_append)
          all_goals first | exact natToDec_isAscii _ | exact isAsciiString_of_bool (by decide)
      repeat' (with_reducible apply isAsciiString_append)
      all_goals first
        | exact hw | exact hh
        | exact encodeHtml_isAscii _
        | exact natToDec_isAscii _
        | exact isAsciiString_of_bool (by decide)
    | .input ty name val title chk cls => by
      simp only [serializeNode]
      have hnm : isAsciiString (if name.isEmpty then "" else " name=\"" ++ encodeHtml name ++ "\"") := by
        split
        · exact isAsciiString_empty
        · repeat' (with_reducible apply isAsciiString_append)
          all_goals first | exact encodeHtml_isAscii _ | exact isAsciiString_of_bool (by decide)
      have hvl : isAsciiString (if val.isEmpty && ty != .hidden && ty != .submit then "" else " value=\"" ++ encodeHtml val ++ "\"") := by
        split
        · exact isAsciiString_empty
        · repeat' (with_reducible apply isAsciiString_append)
          all_goals first | exact encodeHtml_isAscii _ | exact isAsciiString_of_bool (by decide)
      have httl : isAsciiString (if title.isEmpty then "" else " title=\"" ++ encodeHtml title ++ "\"") := by
        split
        · exact isAsciiString_empty
        · repeat' (with_reducible apply isAsciiString_append)
          all_goals first | exact encodeHtml_isAscii _ | exact isAsciiString_of_bool (by decide)
      have hchk : isAsciiString (if chk && (ty == .checkbox || ty == .radio) then " checked" else "") := by
        split <;> exact isAsciiString_of_bool (by decide)
      repeat' (with_reducible apply isAsciiString_append)
      all_goals first
        | exact hnm | exact hvl | exact httl | exact hchk
        | exact serializeInputType_isAscii ty
        | exact encodeHtml_isAscii _
        | exact natToDec_isAscii _
        | exact isAsciiString_of_bool (by decide)
    | .table cls al cp cs bdr wp wpx rows => by
      simp only [serializeNode]
      have hbdr : isAsciiString (if bdr == 0 then "" else " border=\"" ++ natToDec bdr ++ "\"") := by
        split
        · exact isAsciiString_empty
        · repeat' (with_reducible apply isAsciiString_append)
          all_goals first | exact natToDec_isAscii _ | exact isAsciiString_of_bool (by decide)
      have hw : isAsciiString
          (match wp with
           | some pct => " width=\"" ++ natToDec pct ++ "%\""
           | none =>
             match wpx with
             | some px => if px > 0 then " width=\"" ++ natToDec px ++ "\"" else ""
             | none => "") := by
        cases wp with
        | some pct =>
          repeat' (with_reducible apply isAsciiString_append)
          all_goals first | exact natToDec_isAscii _ | exact isAsciiString_of_bool (by decide)
        | none =>
          cases wpx with
          | none => exact isAsciiString_empty
          | some px =>
            dsimp only
            split
            · repeat' (with_reducible apply isAsciiString_append)
              all_goals first | exact natToDec_isAscii _ | exact isAsciiString_of_bool (by decide)
            · exact isAsciiString_empty
      repeat' (with_reducible apply isAsciiString_append)
      all_goals first
        | exact hbdr | exact hw
        | exact serializeTableAlign_isAscii al
        | exact natToDec_isAscii _
        | exact serializeRows_isAscii rows
        | exact isAsciiString_of_bool (by decide)
    | .disclosureTrigger wid io cls lbl => by
      simp only [serializeNode]
      have hmk : isAsciiString (if io then "[-]" else "[+]") := by
        split <;> exact isAsciiString_of_bool (by decide)
      have hio : isAsciiString (if io then "true" else "false") := by
        split <;> exact isAsciiString_of_bool (by decide)
      repeat' (with_reducible apply isAsciiString_append)
      all_goals first
        | exact hmk
        | exact hio
        | exact natToDec_isAscii _
        | exact serializeNodes_isAscii lbl
        | exact isAsciiString_of_bool (by decide)
    | .disclosurePanel wid cls cs => by
      simp only [serializeNode]
      repeat' (with_reducible apply isAsciiString_append)
      all_goals first
        | exact natToDec_isAscii _
        | exact serializeNodes_isAscii cs
        | exact isAsciiString_of_bool (by decide)
    | .tabTrigger wid idx cnt _ cls lbl => by
      simp only [serializeNode]
      repeat' (with_reducible apply isAsciiString_append)
      all_goals first
        | exact natToDec_isAscii _
        | exact serializeNodes_isAscii lbl
        | exact isAsciiString_of_bool (by decide)
    | .tabPanel wid idx cls cs => by
      simp only [serializeNode]
      repeat' (with_reducible apply isAsciiString_append)
      all_goals first
        | exact natToDec_isAscii _
        | exact serializeNodes_isAscii cs
        | exact isAsciiString_of_bool (by decide)

  private theorem serializeNodes_isAscii {nc nw : Nat} :
      ∀ (ns : List (Html401Node nc nw)), isAsciiString (serializeNodes ns)
    | [] => by simp only [serializeNodes]; exact isAsciiString_empty
    | n :: ns => by
      simp only [serializeNodes]
      exact isAsciiString_append (serializeNode_isAscii n) (serializeNodes_isAscii ns)

  private theorem serializeRow_isAscii {nc nw : Nat} :
      ∀ (r : Html401Row nc nw), isAsciiString (serializeRow r)
    | .mk cells => by
      simp only [serializeRow]
      repeat' (with_reducible apply isAsciiString_append)
      all_goals first | exact serializeCells_isAscii cells | exact isAsciiString_of_bool (by decide)

  private theorem serializeRows_isAscii {nc nw : Nat} :
      ∀ (rs : List (Html401Row nc nw)), isAsciiString (serializeRows rs)
    | [] => by simp only [serializeRows]; exact isAsciiString_empty
    | r :: rs => by
      simp only [serializeRows]
      exact isAsciiString_append (serializeRow_isAscii r) (serializeRows_isAscii rs)

  private theorem serializeCell_isAscii {nc nw : Nat} :
      ∀ (c : Html401Cell nc nw), isAsciiString (serializeCell c)
    | .mk col cls wp wpct ha va nw body => by
      simp only [serializeCell]
      have hha : isAsciiString
          (match ha with | some a => " align=\"" ++ serializeHAlign a ++ "\"" | none => "") := by
        cases ha with
        | none => exact isAsciiString_empty
        | some a =>
          repeat' (with_reducible apply isAsciiString_append)
          all_goals first | exact serializeHAlign_isAscii a | exact isAsciiString_of_bool (by decide)
      have hcs : isAsciiString (if col.val > 1 then " colspan=\"" ++ natToDec col.val ++ "\"" else "") := by
        split
        · repeat' (with_reducible apply isAsciiString_append)
          all_goals first | exact natToDec_isAscii _ | exact isAsciiString_of_bool (by decide)
        · exact isAsciiString_empty
      have hwp : isAsciiString
          (match wpct with
           | some pct => " width=\"" ++ natToDec pct ++ "%\""
           | none =>
             match wp with
             | some w => if w > 0 then " width=\"" ++ natToDec w ++ "\"" else ""
             | none => "") := by
        cases wpct with
        | some pct =>
          repeat' (with_reducible apply isAsciiString_append)
          all_goals first | exact natToDec_isAscii _ | exact isAsciiString_of_bool (by decide)
        | none =>
          cases wp with
          | none => exact isAsciiString_empty
          | some w =>
            dsimp only
            split
            · repeat' (with_reducible apply isAsciiString_append)
              all_goals first | exact natToDec_isAscii _ | exact isAsciiString_of_bool (by decide)
            · exact isAsciiString_empty
      have hva : isAsciiString (match va with | .top => "" | _ => " valign=\"" ++ serializeVAlign va ++ "\"") := by
        cases va <;> exact isAsciiString_of_bool (by decide)
      have hnw : isAsciiString (if nw then " nowrap" else "") := by
        split <;> exact isAsciiString_of_bool (by decide)
      repeat' (with_reducible apply isAsciiString_append)
      all_goals first
        | exact hha | exact hva | exact hcs | exact hwp | exact hnw
        | exact natToDec_isAscii _
        | exact serializeNodes_isAscii body
        | exact isAsciiString_of_bool (by decide)

  private theorem serializeCells_isAscii {nc nw : Nat} :
      ∀ (cs : List (Html401Cell nc nw)), isAsciiString (serializeCells cs)
    | [] => by simp only [serializeCells]; exact isAsciiString_empty
    | c :: cs => by
      simp only [serializeCells]
      exact isAsciiString_append (serializeCell_isAscii c) (serializeCells_isAscii cs)
end

private theorem serializeBodyCss_isAscii (m p : Edges) :
    isAsciiString (serializeBodyCss m p) := by
  unfold serializeBodyCss
  split
  · exact isAsciiString_empty
  · repeat' (with_reducible apply isAsciiString_append)
    all_goals first | exact serializeEdges_isAscii _ | exact isAsciiString_of_bool (by decide)

private theorem serializeCss_isAscii (doc : Html401Doc) :
    isAsciiString (serializeCss doc) := by
  unfold serializeCss
  repeat' (with_reducible apply isAsciiString_append)
  all_goals first
    | exact baseCssLines_isAscii
    | exact serializeBodyCss_isAscii _ _
    | exact serializeSheetList_isAscii _ _
    | exact isAsciiString_of_bool (by decide)

/-- Theorem 18a: `serialize` produces strictly 7-bit US-ASCII output for every `Html401Doc`. -/
theorem serialize_doc_isAscii (doc : Html401Doc) :
    isAsciiString (serialize doc) := by
  unfold serialize
  dsimp only
  have hscript : isAsciiString
      (if doc.microJS.widgets.isEmpty then ""
       else "<script type=\"text/javascript\">\n" ++ emitMicroJS doc.microJS ++ "\n</script>\n") := by
    split
    · exact isAsciiString_empty
    · repeat' (with_reducible apply isAsciiString_append)
      all_goals first | exact emitMicroJS_isAscii _ | exact isAsciiString_of_bool (by decide)
  repeat' (with_reducible apply isAsciiString_append)
  all_goals first
    | exact hscript
    | exact encodeHtml_isAscii _
    | exact serializeCss_isAscii _
    | exact rgbToHex_isAscii _
    | exact serializeNodes_isAscii _
    | exact isAsciiString_of_bool (by decide)

/-- Theorem 18b: End-to-end compiled HTML output `serialize (compile doc)` is strictly 7-bit US-ASCII. -/
theorem serialize_isAscii (doc : ModernDoc) :
    isAsciiString (serialize (compile doc)) :=
  serialize_doc_isAscii (compile doc)

/-- Theorem 19: `encodeHtml s` never contains raw `<` or `>` characters (no HTML tag injection). -/
theorem encodeHtml_no_tag_injection (s : String) :
    '<' ∉ (encodeHtml s).toList ∧ '>' ∉ (encodeHtml s).toList :=
  encodeHtml_no_raw_tags s

/-! ## 9. Verified CSS1 Safety & No-`</style>`-Breakout Theorems -/

private theorem no_char_append {c : Char} {a b : String}
    (ha : c ∉ a.toList) (hb : c ∉ b.toList) : c ∉ (a ++ b).toList := by
  intro hm
  rw [string_toList_append, List.mem_append] at hm
  cases hm with
  | inl h1 => exact ha h1
  | inr h2 => exact hb h2

private theorem no_char_joinLines {c : Char} {xs : List String}
    (hc : c ≠ '\n') (h : ∀ s ∈ xs, c ∉ s.toList) : c ∉ (joinLines xs).toList := by
  induction xs with
  | nil => simp [joinLines]
  | cons s ss ih =>
    cases ss with
    | nil => exact h s (List.Mem.head [])
    | cons s2 ss2 =>
      unfold joinLines
      apply no_char_append
      · apply no_char_append
        · exact h s (List.Mem.head _)
        · intro hm; simp at hm; exact hc hm
      · exact ih (fun x hx => h x (List.Mem.tail s hx))

private theorem serializePx_no_lt (n : Nat) : '<' ∉ (serializePx n).toList := by
  unfold serializePx
  split
  · decide
  · exact no_char_append (natToDec_no_lt n) (by decide)

private theorem serializeEdges_no_lt (e : Edges) : '<' ∉ (serializeEdges e).toList := by
  unfold serializeEdges
  split
  · exact serializePx_no_lt _
  · split
    · repeat' (with_reducible apply no_char_append)
      all_goals first | exact serializePx_no_lt _ | decide
    · repeat' (with_reducible apply no_char_append)
      all_goals first | exact serializePx_no_lt _ | decide

private theorem serializeBorderSide_no_lt (side : String) (hs : '<' ∉ side.toList)
    (px : Nat) (color : RGB) : '<' ∉ (serializeBorderSide side px color).toList := by
  unfold serializeBorderSide
  split
  · decide
  · repeat' (with_reducible apply no_char_append)
    all_goals first
      | exact hs
      | exact natToDec_no_lt _
      | exact rgbToCssHex_no_char color '<' (by decide) (by decide)
      | decide

private theorem serializeBoxStyle_no_lt (b : BoxStyle) : '<' ∉ (serializeBoxStyle b).toList := by
  cases b with
  | sized w h m =>
    unfold serializeBoxStyle; dsimp only
    repeat' (with_reducible apply no_char_append)
    · cases w with
      | none => decide
      | some px =>
        dsimp only; split
        · repeat' (with_reducible apply no_char_append)
          all_goals first | exact natToDec_no_lt _ | decide
        · decide
    · cases h with
      | none => decide
      | some px =>
        dsimp only; split
        · repeat' (with_reducible apply no_char_append)
          all_goals first | exact natToDec_no_lt _ | decide
        · decide
    · split
      · decide
      · repeat' (with_reducible apply no_char_append)
        all_goals first | exact serializeEdges_no_lt _ | decide
  | framed p bd bdc m =>
    unfold serializeBoxStyle; dsimp only
    repeat' (with_reducible apply no_char_append)
    · split
      · decide
      · repeat' (with_reducible apply no_char_append)
        all_goals first | exact serializeEdges_no_lt _ | decide
    · exact serializeBorderSide_no_lt "top" (by decide) bd.top bdc.top
    · exact serializeBorderSide_no_lt "right" (by decide) bd.right bdc.right
    · exact serializeBorderSide_no_lt "bottom" (by decide) bd.bottom bdc.bottom
    · exact serializeBorderSide_no_lt "left" (by decide) bd.left bdc.left
    · split
      · decide
      · repeat' (with_reducible apply no_char_append)
        all_goals first | exact serializeEdges_no_lt _ | decide

private theorem serializeStyleRule_no_lt (idx : Nat) (st : Style2000) :
    '<' ∉ (serializeStyleRule idx st).toList := by
  unfold serializeStyleRule; dsimp only
  have hff : '<' ∉ (if st.fontFamily == .verdana then "" else "font-family:" ++ serializeFontFamily st.fontFamily ++ ";").toList := by
    cases st.fontFamily <;> decide
  have hbg : '<' ∉ (match st.bgColor with | some c => "background-color:" ++ rgbToCssHex c ++ ";" | none => "").toList := by
    cases st.bgColor with
    | none => decide
    | some c =>
      repeat' (with_reducible apply no_char_append)
      all_goals first | exact rgbToCssHex_no_char c '<' (by decide) (by decide) | decide
  have hbgi : '<' ∉ (match st.bgImage with | some img => "background-image:url(\"" ++ img.val ++ "\");background-repeat:no-repeat;background-position:center top;" | none => "").toList := by
    cases st.bgImage with
    | none => decide
    | some img =>
      repeat' (with_reducible apply no_char_append)
      all_goals first | exact sanitizeCssUrl_no_lt img.property | decide
  have hfw : '<' ∉ (if st.bold then "font-weight:bold;" else "").toList := by cases st.bold <;> decide
  have hfs : '<' ∉ (if st.italic then "font-style:italic;" else "").toList := by cases st.italic <;> decide
  have htd : '<' ∉ (if st.underline then "text-decoration:underline;" else "").toList := by cases st.underline <;> decide
  have htt : '<' ∉ (if st.uppercase then "text-transform:uppercase;" else "").toList := by cases st.uppercase <;> decide
  have hlh : '<' ∉ (match st.lineHeightPct with | some pct => "line-height:" ++ natToDec pct ++ "%;" | none => "").toList := by
    cases st.lineHeightPct with
    | none => decide
    | some pct =>
      repeat' (with_reducible apply no_char_append)
      all_goals first | exact natToDec_no_lt _ | decide
  have hta : '<' ∉ (match st.textAlign with | .left => "" | al => "text-align:" ++ serializeHAlign al ++ ";").toList := by
    cases st.textAlign <;> decide
  have hws : '<' ∉ (if st.preformatted then "white-space:pre;" else if st.nowrap then "white-space:nowrap;" else "").toList := by
    cases st.preformatted
    · simp only [Bool.false_eq_true, ↓reduceIte]; cases st.nowrap <;> decide
    · simp only [↓reduceIte]; decide
  have hls : '<' ∉ (if st.listStyleNone then "list-style-type:none;" else "").toList := by cases st.listStyleNone <;> decide
  have hov : '<' ∉ (if st.overflowAuto then "overflow:auto;" else "").toList := by cases st.overflowAuto <;> decide
  have hdisp : '<' ∉ (if st.displayNone then "display:none;" else if st.blockDisplay then "display:block;" else if st.inlineDisplay then "display:inline;" else "").toList := by
    cases st.displayNone
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases st.blockDisplay
      · simp only [Bool.false_eq_true, ↓reduceIte]; cases st.inlineDisplay <;> decide
      · simp only [↓reduceIte]; decide
    · simp only [↓reduceIte]; decide
  repeat' (with_reducible apply no_char_append)
  all_goals first
    | exact hff | exact hbg | exact hbgi | exact hfw | exact hfs | exact htd | exact htt
    | exact hlh | exact hta | exact hws | exact hls | exact hov | exact hdisp
    | exact natToDec_no_lt _
    | exact rgbToCssHex_no_char _ '<' (by decide) (by decide)
    | exact serializeBoxStyle_no_lt _
    | decide

private theorem serializeSheetList_no_lt (idx : Nat) (xs : List Style2000) :
    '<' ∉ (serializeSheetList idx xs).toList := by
  induction xs generalizing idx with
  | nil => simp only [serializeSheetList]; decide
  | cons st rest ih =>
    simp only [serializeSheetList]
    exact no_char_append (serializeStyleRule_no_lt idx st) (ih (idx + 1))

private theorem baseCssLines_no_lt : '<' ∉ (joinLines baseCssLines).toList := by
  apply no_char_joinLines (by decide)
  intro s hs hm
  have hall : baseCssLines.all (fun line => line.toList.all (fun c => c != '<')) = true := by decide
  rw [List.all_eq_true] at hall
  have hline := hall s hs
  rw [List.all_eq_true] at hline
  have hne := hline '<' hm
  simp at hne

private theorem serializeBodyCss_no_lt (m p : Edges) :
    '<' ∉ (serializeBodyCss m p).toList := by
  unfold serializeBodyCss
  split
  · decide
  · repeat' (with_reducible apply no_char_append)
    all_goals first | exact serializeEdges_no_lt _ | decide

/-- Theorem 20a: `serializeCss doc` never contains `'<'` (impossible to inject tags or break out of `<style>`). -/
theorem serializeCss_no_lt (doc : Html401Doc) :
    '<' ∉ (serializeCss doc).toList := by
  unfold serializeCss
  repeat' (with_reducible apply no_char_append)
  all_goals first
    | exact baseCssLines_no_lt
    | exact serializeBodyCss_no_lt _ _
    | exact serializeSheetList_no_lt _ _
    | decide

/-- Theorem 20b: `serializeCss (compile doc)` never contains `"</"` (no `</style>` breakout). -/
theorem serializeCss_no_breakout (doc : ModernDoc) :
    containsSubstr (serializeCss (compile doc)) "</" = false :=
  containsSubstr_false_of_char_not_mem (c := '<') (by decide) (serializeCss_no_lt (compile doc))

/-! ### CSS1-Only Guarantee (No Modern CSS Functions/Properties) -/

private theorem no_lparen_in_baseCssLines : '(' ∉ (joinLines baseCssLines).toList := by
  apply no_char_joinLines (by decide)
  intro s hs hm
  have hall : baseCssLines.all (fun line => line.toList.all (fun c => c != '(')) = true := by decide
  rw [List.all_eq_true] at hall
  have hline := hall s hs
  rw [List.all_eq_true] at hline
  have hne := hline '(' hm
  simp at hne

private theorem serializePx_no_lparen (n : Nat) : '(' ∉ (serializePx n).toList := by
  unfold serializePx
  split
  · decide
  · exact no_char_append (natToDec_no_char n '(' (by decide)) (by decide)

private theorem serializeEdges_no_lparen (e : Edges) : '(' ∉ (serializeEdges e).toList := by
  unfold serializeEdges
  split
  · exact serializePx_no_lparen _
  · split
    · repeat' (with_reducible apply no_char_append)
      all_goals first | exact serializePx_no_lparen _ | decide
    · repeat' (with_reducible apply no_char_append)
      all_goals first | exact serializePx_no_lparen _ | decide

private theorem serializeBodyCss_no_lparen (m p : Edges) :
    '(' ∉ (serializeBodyCss m p).toList := by
  unfold serializeBodyCss
  split
  · decide
  · repeat' (with_reducible apply no_char_append)
    all_goals first | exact serializeEdges_no_lparen _ | decide

private theorem serializeBorderSide_no_lparen (side : String) (hs : '(' ∉ side.toList)
    (px : Nat) (color : RGB) : '(' ∉ (serializeBorderSide side px color).toList := by
  unfold serializeBorderSide
  split
  · decide
  · repeat' (with_reducible apply no_char_append)
    all_goals first
      | exact hs
      | exact natToDec_no_char _ '(' (by decide)
      | exact rgbToCssHex_no_char color '(' (by decide) (by decide)
      | decide

private theorem serializeBoxStyle_no_lparen (b : BoxStyle) :
    '(' ∉ (serializeBoxStyle b).toList := by
  cases b with
  | sized w h m =>
    unfold serializeBoxStyle; dsimp only
    repeat' (with_reducible apply no_char_append)
    · cases w with
      | none => decide
      | some px =>
        dsimp only; split
        · repeat' (with_reducible apply no_char_append)
          all_goals first | exact natToDec_no_char _ '(' (by decide) | decide
        · decide
    · cases h with
      | none => decide
      | some px =>
        dsimp only; split
        · repeat' (with_reducible apply no_char_append)
          all_goals first | exact natToDec_no_char _ '(' (by decide) | decide
        · decide
    · split
      · decide
      · repeat' (with_reducible apply no_char_append)
        all_goals first | exact serializeEdges_no_lparen _ | decide
  | framed p bd bdc m =>
    unfold serializeBoxStyle; dsimp only
    repeat' (with_reducible apply no_char_append)
    · split
      · decide
      · repeat' (with_reducible apply no_char_append)
        all_goals first | exact serializeEdges_no_lparen _ | decide
    · exact serializeBorderSide_no_lparen "top" (by decide) bd.top bdc.top
    · exact serializeBorderSide_no_lparen "right" (by decide) bd.right bdc.right
    · exact serializeBorderSide_no_lparen "bottom" (by decide) bd.bottom bdc.bottom
    · exact serializeBorderSide_no_lparen "left" (by decide) bd.left bdc.left
    · split
      · decide
      · repeat' (with_reducible apply no_char_append)
        all_goals first | exact serializeEdges_no_lparen _ | decide

/-- Helper: any string without `'('` cannot contain a needle that contains `'('`. -/
private theorem containsSubstr_false_of_no_lparen {s needle : String}
    (hc : '(' ∈ needle.toList) (hnot : '(' ∉ s.toList) :
    containsSubstr s needle = false :=
  containsSubstr_false_of_char_not_mem hc hnot

/-- Helper: `background-image:url("img.val");...` contains no forbidden CSS function `rgba(`, `var(`, `expression(`, `calc(`. -/
private theorem bgImage_no_modern_fn (img : SafeCssUrl) (needle : String)
    (hne : needle.toList ≠ []) (hsep : '"' ∉ needle.toList)
    (hlp : '(' ∈ needle.toList)
    (hpre : containsSubstr "background-image:url(" needle = false) :
    containsSubstr ("background-image:url(\"" ++ img.val ++ "\");background-repeat:no-repeat;background-position:center top;") needle = false := by
  unfold containsSubstr at hpre ⊢
  have heq : ("background-image:url(\"" ++ img.val ++ "\");background-repeat:no-repeat;background-position:center top;").toList =
      "background-image:url(".toList ++ '"' :: (img.val.toList ++ '"' :: ");background-repeat:no-repeat;background-position:center top;".toList) := by
    simp [string_toList_append]
  rw [heq, listContainsSublist_append_sep_pub hne hsep, hpre, Bool.false_or,
      listContainsSublist_append_sep_pub hne hsep]
  rw [listContainsSublist_false_of_char_not_mem hlp (sanitizeCssUrl_no_lparen img.property),
      listContainsSublist_false_of_char_not_mem hlp (by decide)]
  rfl

/-- Abstract 3-part composition lemma: if `head` ends in `";"` and has no `'('`, `mid` ends in `";"` and avoids `needle`, and `tail` has no `'('`, then `((headPre ++ ";") ++ (midPre ++ ";")) ++ tail` avoids `needle`. -/
private theorem three_part_no_modern_fn (headPre midPre tail needle : String)
    (hne : needle.toList ≠ []) (hsemi : ';' ∉ needle.toList)
    (hlp : '(' ∈ needle.toList)
    (hhead : '(' ∉ headPre.toList)
    (hmid : containsSubstr (midPre ++ ";") needle = false)
    (htail : '(' ∉ tail.toList) :
    containsSubstr (((headPre ++ ";") ++ (midPre ++ ";")) ++ tail) needle = false := by
  unfold containsSubstr at hmid ⊢
  have heq : (((headPre ++ ";") ++ (midPre ++ ";")) ++ tail).toList =
      headPre.toList ++ ';' :: (midPre.toList ++ ';' :: tail.toList) := by
    simp [string_toList_append, List.append_assoc]
  rw [heq, listContainsSublist_append_sep_pub hne hsemi,
      listContainsSublist_false_of_char_not_mem hlp hhead, Bool.false_or,
      listContainsSublist_append_sep_pub hne hsemi]
  have hmid_f : listContainsSublist midPre.toList needle.toList = false := by
    have hsplit := listContainsSublist_append_sep_pub (xs := midPre.toList) (ys := []) (sep := ';') hne hsemi
    have hmidEq : (midPre ++ ";").toList = midPre.toList ++ ';' :: [] := by
      simp [string_toList_append]
    rw [hmidEq, hsplit, Bool.or_eq_false_iff] at hmid
    exact hmid.1
  rw [hmid_f, Bool.false_or]
  exact listContainsSublist_false_of_char_not_mem hlp htail

private theorem serializeStyleRule_no_modern_fn (idx : Nat) (st : Style2000) (needle : String)
    (hne : needle.toList ≠ []) (hsemi : ';' ∉ needle.toList) (hquote : '"' ∉ needle.toList)
    (hlp : '(' ∈ needle.toList)
    (hpre : containsSubstr "background-image:url(" needle = false) :
    containsSubstr (serializeStyleRule idx st) needle = false := by
  unfold serializeStyleRule; dsimp only
  let headPre :=
    ".s" ++ natToDec idx ++ "{" ++
    (if st.fontFamily == .verdana then "" else "font-family:" ++ serializeFontFamily st.fontFamily ++ ";") ++
    "font-size:" ++ natToDec st.fontSizePx.val ++ "px;" ++
    "color:" ++ rgbToCssHex st.textColor ++
    (match st.bgColor with | some c => ";background-color:" ++ rgbToCssHex c | none => "")
  let tail :=
    ((if st.bold then "font-weight:bold;" else "") ++
    (if st.italic then "font-style:italic;" else "") ++
    (if st.underline then "text-decoration:underline;" else "") ++
    (if st.uppercase then "text-transform:uppercase;" else "") ++
    (match st.lineHeightPct with | some pct => "line-height:" ++ natToDec pct ++ "%;" | none => "") ++
    (match st.textAlign with | .left => "" | al => "text-align:" ++ serializeHAlign al ++ ";") ++
    (if st.preformatted then "white-space:pre;" else if st.nowrap then "white-space:nowrap;" else "") ++
    (if st.listStyleNone then "list-style-type:none;" else "") ++
    (if st.overflowAuto then "overflow:auto;" else "") ++
    (if st.displayNone then "display:none;" else if st.blockDisplay then "display:block;" else if st.inlineDisplay then "display:inline;" else "") ++
    serializeBoxStyle st.box) ++ "}\n"
  have hhead_no_lp : '(' ∉ headPre.toList := by
    dsimp only [headPre]
    have hff : '(' ∉ (if st.fontFamily == .verdana then "" else "font-family:" ++ serializeFontFamily st.fontFamily ++ ";").toList := by
      cases st.fontFamily <;> decide
    have hbg : '(' ∉ (match st.bgColor with | some c => ";background-color:" ++ rgbToCssHex c | none => "").toList := by
      cases st.bgColor with
      | none => decide
      | some c =>
        repeat' (with_reducible apply no_char_append)
        all_goals first | exact rgbToCssHex_no_char c '(' (by decide) (by decide) | decide
    repeat' (with_reducible apply no_char_append)
    all_goals first
      | exact hff | exact hbg
      | exact natToDec_no_char _ '(' (by decide)
      | exact rgbToCssHex_no_char _ '(' (by decide) (by decide)
      | decide
  have htail_no_lp : '(' ∉ tail.toList := by
    dsimp only [tail]
    have hfw : '(' ∉ (if st.bold then "font-weight:bold;" else "").toList := by cases st.bold <;> decide
    have hfs : '(' ∉ (if st.italic then "font-style:italic;" else "").toList := by cases st.italic <;> decide
    have htd : '(' ∉ (if st.underline then "text-decoration:underline;" else "").toList := by cases st.underline <;> decide
    have htt : '(' ∉ (if st.uppercase then "text-transform:uppercase;" else "").toList := by cases st.uppercase <;> decide
    have hlh : '(' ∉ (match st.lineHeightPct with | some pct => "line-height:" ++ natToDec pct ++ "%;" | none => "").toList := by
      cases st.lineHeightPct with
      | none => decide
      | some pct =>
        repeat' (with_reducible apply no_char_append)
        all_goals first | exact natToDec_no_char _ '(' (by decide) | decide
    have hta : '(' ∉ (match st.textAlign with | .left => "" | al => "text-align:" ++ serializeHAlign al ++ ";").toList := by
      cases st.textAlign <;> decide
    have hws : '(' ∉ (if st.preformatted then "white-space:pre;" else if st.nowrap then "white-space:nowrap;" else "").toList := by
      cases st.preformatted
      · simp only [Bool.false_eq_true, ↓reduceIte]; cases st.nowrap <;> decide
      · simp only [↓reduceIte]; decide
    have hls : '(' ∉ (if st.listStyleNone then "list-style-type:none;" else "").toList := by cases st.listStyleNone <;> decide
    have hov : '(' ∉ (if st.overflowAuto then "overflow:auto;" else "").toList := by cases st.overflowAuto <;> decide
    have hdisp : '(' ∉ (if st.displayNone then "display:none;" else if st.blockDisplay then "display:block;" else if st.inlineDisplay then "display:inline;" else "").toList := by
      cases st.displayNone
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases st.blockDisplay
        · simp only [Bool.false_eq_true, ↓reduceIte]; cases st.inlineDisplay <;> decide
        · simp only [↓reduceIte]; decide
      · simp only [↓reduceIte]; decide
    repeat' (with_reducible apply no_char_append)
    all_goals first
      | exact hfw | exact hfs | exact htd | exact htt | exact hlh | exact hta
      | exact hws | exact hls | exact hov | exact hdisp
      | exact serializeBoxStyle_no_lparen _
      | decide
  have hhead_eq :
      ".s" ++ natToDec idx ++ "{" ++
      (if st.fontFamily == .verdana then "" else "font-family:" ++ serializeFontFamily st.fontFamily ++ ";") ++
      "font-size:" ++ natToDec st.fontSizePx.val ++ "px;" ++
      "color:" ++ rgbToCssHex st.textColor ++ ";" ++
      (match st.bgColor with | some c => "background-color:" ++ rgbToCssHex c ++ ";" | none => "") =
      headPre ++ ";" := by
    dsimp only [headPre]
    cases st.bgColor with
    | none => simp [String.append_assoc]
    | some c =>
      have : ∀ (a b : String), a ++ ";" ++ ("background-color:" ++ b ++ ";") =
          a ++ (";background-color:" ++ b) ++ ";" := by
        intro a b; apply String.ext; simp [string_toList_append, List.append_assoc]
      exact this _ _
  change containsSubstr ((((".s" ++ natToDec idx ++ "{" ++
      (if st.fontFamily == .verdana then "" else "font-family:" ++ serializeFontFamily st.fontFamily ++ ";") ++
      "font-size:" ++ natToDec st.fontSizePx.val ++ "px;" ++
      "color:" ++ rgbToCssHex st.textColor ++ ";" ++
      (match st.bgColor with | some c => "background-color:" ++ rgbToCssHex c ++ ";" | none => "")) ++
      (match st.bgImage with | some img => "background-image:url(\"" ++ img.val ++ "\");background-repeat:no-repeat;background-position:center top;" | none => "")) ++
      tail)) needle = false
  rw [hhead_eq]
  cases st.bgImage with
  | none =>
    apply containsSubstr_false_of_no_lparen hlp
    exact no_char_append (no_char_append (no_char_append hhead_no_lp (by decide)) (by decide)) htail_no_lp
  | some img =>
    dsimp only
    have hmid_eq : ("background-image:url(\"" ++ img.val ++ "\");background-repeat:no-repeat;background-position:center top") ++ ";" =
        "background-image:url(\"" ++ img.val ++ "\");background-repeat:no-repeat;background-position:center top;" := by
      apply String.ext; simp [string_toList_append, List.append_assoc]
    have hmid : containsSubstr (("background-image:url(\"" ++ img.val ++ "\");background-repeat:no-repeat;background-position:center top") ++ ";") needle = false := by
      rw [hmid_eq]; exact bgImage_no_modern_fn img needle hne hquote hlp hpre
    rw [← hmid_eq]
    exact three_part_no_modern_fn headPre
      ("background-image:url(\"" ++ img.val ++ "\");background-repeat:no-repeat;background-position:center top")
      tail needle hne hsemi hlp hhead_no_lp hmid htail_no_lp

private theorem append_rbrace_nl_endsWith_nl (a b : String) :
    ∃ pre, (a ++ (b ++ "}\n")).toList = pre ++ ['\n'] :=
  ⟨(a ++ b ++ "}").toList, by simp [string_toList_append, List.append_assoc]⟩

private theorem serializeStyleRule_endsWith_nl (idx : Nat) (st : Style2000) :
    ∃ pre, (serializeStyleRule idx st).toList = pre ++ ['\n'] := by
  unfold serializeStyleRule; dsimp only
  exact append_rbrace_nl_endsWith_nl _ _

private theorem serializeSheetList_no_modern_fn (idx : Nat) (xs : List Style2000) (needle : String)
    (hne : needle.toList ≠ []) (hnl : '\n' ∉ needle.toList)
    (hsemi : ';' ∉ needle.toList) (hquote : '"' ∉ needle.toList)
    (hlp : '(' ∈ needle.toList)
    (hpre : containsSubstr "background-image:url(" needle = false) :
    containsSubstr (serializeSheetList idx xs) needle = false := by
  induction xs generalizing idx with
  | nil =>
    unfold serializeSheetList containsSubstr
    cases h : needle.toList with
    | nil => exact absurd h hne
    | cons _ _ => rfl
  | cons st rest ih =>
    simp only [serializeSheetList]
    exact containsSubstr_append_endsWith_sep (sep := '\n') hne hnl
      (serializeStyleRule_endsWith_nl idx st)
      (serializeStyleRule_no_modern_fn idx st needle hne hsemi hquote hlp hpre)
      (ih (idx + 1))

private theorem serializeCss_no_modern_fn (doc : Html401Doc) (needle : String)
    (hne : needle.toList ≠ []) (hnl : '\n' ∉ needle.toList)
    (hsemi : ';' ∉ needle.toList) (hquote : '"' ∉ needle.toList)
    (hlp : '(' ∈ needle.toList)
    (hpre : containsSubstr "background-image:url(" needle = false) :
    containsSubstr (serializeCss doc) needle = false := by
  unfold serializeCss
  have h1 : containsSubstr (joinLines baseCssLines) needle = false :=
    containsSubstr_false_of_no_lparen hlp no_lparen_in_baseCssLines
  have h2 : containsSubstr (serializeBodyCss doc.bodyMargin doc.bodyPadding) needle = false :=
    containsSubstr_false_of_no_lparen hlp (serializeBodyCss_no_lparen _ _)
  have h3 : containsSubstr (serializeSheetList 0 doc.sheet.toList) needle = false :=
    serializeSheetList_no_modern_fn 0 doc.sheet.toList needle hne hnl hsemi hquote hlp hpre
  have h23 : containsSubstr (serializeBodyCss doc.bodyMargin doc.bodyPadding ++ serializeSheetList 0 doc.sheet.toList) needle = false := by
    unfold serializeBodyCss
    split
    · simpa using h3
    · apply containsSubstr_append_endsWith_sep (sep := '\n') hne hnl _ _ h3
      · refine ⟨("body{margin:" ++ serializeEdges doc.bodyMargin ++ ";padding:" ++ serializeEdges doc.bodyPadding ++ "}").toList, ?_⟩
        simp [string_toList_append, List.append_assoc]
      · exact containsSubstr_false_of_no_lparen hlp (by
          repeat' (with_reducible apply no_char_append)
          all_goals first | exact serializeEdges_no_lparen _ | decide)
  have h123 : containsSubstr (joinLines baseCssLines ++ String.singleton '\n' ++ (serializeBodyCss doc.bodyMargin doc.bodyPadding ++ serializeSheetList 0 doc.sheet.toList)) needle = false :=
    containsSubstr_append_sep hne hnl h1 h23
  simpa [String.append_assoc] using h123

/-- Theorem 21: `serializeCss (compile doc)` emits strictly CSS1 (no `rgba(`, `var(`, `expression(`, `calc(`). -/
theorem serializeCss_no_modern_css_fns (doc : ModernDoc) :
    containsSubstr (serializeCss (compile doc)) "rgba(" = false ∧
    containsSubstr (serializeCss (compile doc)) "var(" = false ∧
    containsSubstr (serializeCss (compile doc)) "expression(" = false ∧
    containsSubstr (serializeCss (compile doc)) "calc(" = false :=
  ⟨ serializeCss_no_modern_fn (compile doc) "rgba(" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  , serializeCss_no_modern_fn (compile doc) "var(" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  , serializeCss_no_modern_fn (compile doc) "expression(" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  , serializeCss_no_modern_fn (compile doc) "calc(" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟩

/-! ## 10. Verified HTML 4.01 Tag-Whitelist Safety (Zero HTML5 Tags) -/

/-- Specification of an HTML5 open-tag needle (e.g. `"<header"`, `"<svg"`): starts with `'<'`,
has at least 2 characters, contains no `' '`, `'>'`, `'/'`, `'\n'`, and never matches any HTML 4.01 tag. -/
private structure Html5Needle (needle : String) : Type where
  rest : List Char
  rest_ne : rest ≠ []
  toList_eq : needle.toList = '<' :: rest
  no_space : ' ' ∉ needle.toList
  no_gt : '>' ∉ needle.toList
  no_slash : '/' ∉ needle.toList
  no_nl : '\n' ∉ needle.toList
  no_container : ∀ t : Html401ContainerTag, containsSubstr ("<" ++ serializeTagName t) needle = false
  no_fixed :
    containsSubstr "<br" needle = false ∧
    containsSubstr "<hr" needle = false ∧
    containsSubstr "<a" needle = false ∧
    containsSubstr "<form" needle = false ∧
    containsSubstr "<button" needle = false ∧
    containsSubstr "<img" needle = false ∧
    containsSubstr "<input" needle = false ∧
    containsSubstr "<table" needle = false ∧
    containsSubstr "<tr" needle = false ∧
    containsSubstr "<td" needle = false ∧
    containsSubstr "<div" needle = false ∧
    containsSubstr "<span" needle = false ∧
    containsSubstr "<!DOCTYPE" needle = false ∧
    containsSubstr "<html" needle = false ∧
    containsSubstr "<head" needle = false ∧
    containsSubstr "<meta" needle = false ∧
    containsSubstr "<title" needle = false ∧
    containsSubstr "<style" needle = false ∧
    containsSubstr "<script" needle = false ∧
    containsSubstr "<body" needle = false
  no_microjs : containsSubstr microJSRuntime needle = false

private theorem Html5Needle.ne_nil {needle : String} (hn : Html5Needle needle) :
    needle.toList ≠ [] := by
  rw [hn.toList_eq]; exact List.cons_ne_nil _ _

private theorem Html5Needle.lt_mem {needle : String} (hn : Html5Needle needle) :
    '<' ∈ needle.toList := by
  rw [hn.toList_eq]; exact List.Mem.head _

private theorem Html5Needle.no_lt_prefix {needle : String} (hn : Html5Needle needle)
    {a b : String} (ha : '<' ∉ a.toList) (hb : containsSubstr b needle = false) :
    containsSubstr (a ++ b) needle = false := by
  rw [containsSubstr_no_head_append hn.toList_eq ha]
  exact hb

private theorem Html5Needle.open_sp_prefix {needle : String} (hn : Html5Needle needle)
    {tag attrs tail : String}
    (htag : containsSubstr tag needle = false)
    (hattrs : '<' ∉ attrs.toList)
    (htail : containsSubstr tail needle = false) :
    containsSubstr (tag ++ " " ++ attrs ++ tail) needle = false := by
  have h1 : (tag ++ " " ++ attrs ++ tail).toList = tag.toList ++ ' ' :: (attrs ++ tail).toList := by
    simp [string_toList_append, List.append_assoc]
  unfold containsSubstr at htag ⊢
  rw [h1, listContainsSublist_append_sep_pub hn.ne_nil hn.no_space, htag, Bool.false_or]
  exact hn.no_lt_prefix hattrs htail

private theorem Html5Needle.open_gt_prefix {needle : String} (hn : Html5Needle needle)
    {tag tail : String}
    (htag : containsSubstr tag needle = false)
    (htail : containsSubstr tail needle = false) :
    containsSubstr (tag ++ ">" ++ tail) needle = false := by
  have h1 : (tag ++ ">" ++ tail).toList = tag.toList ++ '>' :: tail.toList := by
    simp [string_toList_append, List.append_assoc]
  unfold containsSubstr at htag htail ⊢
  rw [h1, listContainsSublist_append_sep_pub hn.ne_nil hn.no_gt, htag, htail]
  rfl

private theorem Html5Needle.close_tag_prefix {needle : String} (hn : Html5Needle needle)
    {tag tail : String}
    (htag : '<' ∉ tag.toList)
    (htail : containsSubstr tail needle = false) :
    containsSubstr ("</" ++ tag ++ ">" ++ tail) needle = false := by
  have h1 : ("</" ++ tag ++ ">" ++ tail).toList = ['<'] ++ '/' :: (tag ++ ">" ++ tail).toList := by
    simp [string_toList_append, List.append_assoc]
  unfold containsSubstr at htail ⊢
  rw [h1, listContainsSublist_append_sep_pub hn.ne_nil hn.no_slash]
  have hlt1 : listContainsSublist ['<'] needle.toList = false := by
    rw [hn.toList_eq]
    cases hr : hn.rest with
    | nil => exact absurd hr hn.rest_ne
    | cons _ _ => simp [listContainsSublist, listStartsWith]
  rw [hlt1, Bool.false_or]
  exact hn.no_lt_prefix (no_char_append htag (by decide)) htail

private theorem serializeTagName_no_lt (t : Html401ContainerTag) :
    '<' ∉ (serializeTagName t).toList := by
  cases t <;> decide

private theorem serializeInputType_no_lt (t : Html401InputType) :
    '<' ∉ (serializeInputType t).toList := by
  cases t <;> decide

private theorem serializeFormMethod_no_lt (m : Html401FormMethod) :
    '<' ∉ (serializeFormMethod m).toList := by
  cases m <;> decide

private theorem serializeButtonType_no_lt (b : Html401ButtonType) :
    '<' ∉ (serializeButtonType b).toList := by
  cases b <;> decide

private theorem serializeTableAlign_no_lt (a : TableAlign) :
    '<' ∉ (serializeTableAlign a).toList := by
  cases a <;> decide

private theorem serializeHAlign_no_lt (a : HAlign) :
    '<' ∉ (serializeHAlign a).toList := by
  cases a <;> decide

private theorem serializeVAlign_no_lt (v : VAlign) :
    '<' ∉ (serializeVAlign v).toList := by
  cases v <;> decide

private theorem reassoc_container (t c a1 a2 a3 a4 b tail : String) :
    ("<" ++ t ++ " class=\"s" ++ c ++ "\"" ++ a1 ++ a2 ++ a3 ++ a4 ++ ">" ++ b ++ "</" ++ t ++ ">") ++ tail =
    ("<" ++ t) ++ " " ++ ("class=\"s" ++ c ++ "\"" ++ a1 ++ a2 ++ a3 ++ a4 ++ ">") ++ (b ++ ("</" ++ t ++ ">" ++ tail)) := by
  apply String.ext; simp [string_toList_append, List.append_assoc]

private theorem reassoc_img (src alt w h c tail : String) :
    ("<img src=\"" ++ src ++ "\" alt=\"" ++ alt ++ "\"" ++ w ++ h ++ " class=\"s" ++ c ++ "\">") ++ tail =
    "<img" ++ " " ++ ("src=\"" ++ src ++ "\" alt=\"" ++ alt ++ "\"" ++ w ++ h ++ " class=\"s" ++ c ++ "\">") ++ tail := by
  apply String.ext; simp [string_toList_append, List.append_assoc]

private theorem reassoc_table (c al cp cs bdr w rows tail : String) :
    ("<table class=\"s" ++ c ++ "\"" ++ al ++ " cellpadding=\"" ++ cp ++ "\" cellspacing=\"" ++ cs ++ "\"" ++ bdr ++ w ++ ">\n" ++ rows ++ "</table>\n") ++ tail =
    "<table" ++ " " ++ ("class=\"s" ++ c ++ "\"" ++ al ++ " cellpadding=\"" ++ cp ++ "\" cellspacing=\"" ++ cs ++ "\"" ++ bdr ++ w ++ ">\n") ++
    (rows ++ ("</" ++ "table" ++ ">" ++ ("\n" ++ tail))) := by
  apply String.ext; simp [string_toList_append, List.append_assoc]

private theorem reassoc_td (c ha va cs w nw body tail : String) :
    ("<td class=\"s" ++ c ++ "\"" ++ ha ++ va ++ cs ++ w ++ nw ++ ">" ++ body ++ "</td>") ++ tail =
    "<td" ++ " " ++ ("class=\"s" ++ c ++ "\"" ++ ha ++ va ++ cs ++ w ++ nw ++ ">") ++
    (body ++ ("</" ++ "td" ++ ">" ++ tail)) := by
  apply String.ext; simp [string_toList_append, List.append_assoc]

mutual
  private theorem serializeNode_no_html5 {nc nw : Nat} {needle : String} (hn : Html5Needle needle) :
      ∀ (n : Html401Node nc nw) (tail : String),
        containsSubstr tail needle = false →
        containsSubstr (serializeNode n ++ tail) needle = false
    | .text val, tail, htail => by
      simp only [serializeNode]
      exact hn.no_lt_prefix (encodeHtml_no_raw_tags val).1 htail
    | .br, tail, htail => by
      simp only [serializeNode]
      have heq : "<br>\n" ++ tail = "<br" ++ ">" ++ ("\n" ++ tail) := by
        apply String.ext; simp [string_toList_append, List.append_assoc]
      rw [heq]
      exact hn.open_gt_prefix hn.no_fixed.1 (hn.no_lt_prefix (by decide) htail)
    | .hr cls, tail, htail => by
      simp only [serializeNode]
      have heq : ("<hr class=\"s" ++ natToDec cls.val ++ "\">\n") ++ tail =
          "<hr" ++ " " ++ ("class=\"s" ++ natToDec cls.val ++ "\">\n") ++ tail := by
        apply String.ext; simp [string_toList_append, List.append_assoc]
      rw [heq]
      apply hn.open_sp_prefix hn.no_fixed.2.1 _ htail
      repeat' (with_reducible apply no_char_append)
      all_goals first | exact natToDec_no_lt _ | decide
    | .container tag cls attrs cs, tail, htail => by
      simp only [serializeNode]
      rw [reassoc_container]
      have hattrs : '<' ∉ ("class=\"s" ++ natToDec cls.val ++ "\"" ++
          (match attrs.domId with | some s => " id=\"" ++ encodeHtml s ++ "\"" | none => "") ++
          (match attrs.name with | some s => if s.isEmpty then "" else " name=\"" ++ encodeHtml s ++ "\"" | none => "") ++
          (match attrs.value with | some s => " value=\"" ++ encodeHtml s ++ "\"" | none => "") ++
          (if attrs.selected then " selected" else "") ++ ">").toList := by
        have hid : '<' ∉ (match attrs.domId with | some s => " id=\"" ++ encodeHtml s ++ "\"" | none => "").toList := by
          cases attrs.domId with
          | none => decide
          | some s =>
            repeat' (with_reducible apply no_char_append)
            all_goals first | exact (encodeHtml_no_raw_tags s).1 | decide
        have hnm : '<' ∉ (match attrs.name with | some s => if s.isEmpty then "" else " name=\"" ++ encodeHtml s ++ "\"" | none => "").toList := by
          cases attrs.name with
          | none => decide
          | some s =>
            dsimp only; split
            · decide
            · repeat' (with_reducible apply no_char_append)
              all_goals first | exact (encodeHtml_no_raw_tags s).1 | decide
        have hvl : '<' ∉ (match attrs.value with | some s => " value=\"" ++ encodeHtml s ++ "\"" | none => "").toList := by
          cases attrs.value with
          | none => decide
          | some s =>
            repeat' (with_reducible apply no_char_append)
            all_goals first | exact (encodeHtml_no_raw_tags s).1 | decide
        have hsel : '<' ∉ (if attrs.selected then " selected" else "").toList := by cases attrs.selected <;> decide
        repeat' (with_reducible apply no_char_append)
        all_goals first | exact hid | exact hnm | exact hvl | exact hsel | exact natToDec_no_lt _ | decide
      apply hn.open_sp_prefix (hn.no_container tag) hattrs
      apply serializeNodes_no_html5 hn cs
      exact hn.close_tag_prefix (serializeTagName_no_lt tag) htail
    | .link href _ cls cs, tail, htail => by
      simp only [serializeNode]
      have hattrs : '<' ∉ ("href=\"" ++ encodeHtml href ++ "\" class=\"s" ++ natToDec cls.val ++ "\">").toList := by
        repeat' (with_reducible apply no_char_append)
        all_goals first | exact (encodeHtml_no_raw_tags href).1 | exact natToDec_no_lt _ | decide
      have heq : ("<a href=\"" ++ encodeHtml href ++ "\" class=\"s" ++ natToDec cls.val ++ "\">" ++ serializeNodes cs ++ "</a>") ++ tail =
          "<a" ++ " " ++ ("href=\"" ++ encodeHtml href ++ "\" class=\"s" ++ natToDec cls.val ++ "\">") ++
          (serializeNodes cs ++ ("</" ++ "a" ++ ">" ++ tail)) := by
        apply String.ext; simp [string_toList_append, List.append_assoc]
      rw [heq]
      apply hn.open_sp_prefix hn.no_fixed.2.2.1 hattrs
      apply serializeNodes_no_html5 hn cs
      exact hn.close_tag_prefix (by decide) htail
    | .form act _ meth cls cs, tail, htail => by
      simp only [serializeNode]
      have hattrs : '<' ∉ ("action=\"" ++ encodeHtml act ++ "\" method=\"" ++ serializeFormMethod meth ++ "\" class=\"s" ++ natToDec cls.val ++ "\">\n").toList := by
        repeat' (with_reducible apply no_char_append)
        all_goals first | exact (encodeHtml_no_raw_tags act).1 | exact serializeFormMethod_no_lt meth | exact natToDec_no_lt _ | decide
      have heq : ("<form action=\"" ++ encodeHtml act ++ "\" method=\"" ++ serializeFormMethod meth ++
          "\" class=\"s" ++ natToDec cls.val ++ "\">\n" ++ serializeNodes cs ++ "</form>\n") ++ tail =
          "<form" ++ " " ++ ("action=\"" ++ encodeHtml act ++ "\" method=\"" ++ serializeFormMethod meth ++ "\" class=\"s" ++ natToDec cls.val ++ "\">\n") ++
          (serializeNodes cs ++ ("</" ++ "form" ++ ">" ++ ("\n" ++ tail))) := by
        apply String.ext; simp [string_toList_append, List.append_assoc]
      rw [heq]
      apply hn.open_sp_prefix hn.no_fixed.2.2.2.1 hattrs
      apply serializeNodes_no_html5 hn cs
      exact hn.close_tag_prefix (by decide) (hn.no_lt_prefix (by decide) htail)
    | .button ty name cls cs, tail, htail => by
      simp only [serializeNode]
      have hattrs : '<' ∉ ("type=\"" ++ serializeButtonType ty ++ "\"" ++
          (if name.isEmpty then "" else " name=\"" ++ encodeHtml name ++ "\"") ++
          " class=\"s" ++ natToDec cls.val ++ "\">").toList := by
        have hnm : '<' ∉ (if name.isEmpty then "" else " name=\"" ++ encodeHtml name ++ "\"").toList := by
          split
          · decide
          · repeat' (with_reducible apply no_char_append)
            all_goals first | exact (encodeHtml_no_raw_tags name).1 | decide
        repeat' (with_reducible apply no_char_append)
        all_goals first | exact hnm | exact serializeButtonType_no_lt ty | exact natToDec_no_lt _ | decide
      have heq : ("<button type=\"" ++ serializeButtonType ty ++ "\"" ++
          (if name.isEmpty then "" else " name=\"" ++ encodeHtml name ++ "\"") ++
          " class=\"s" ++ natToDec cls.val ++ "\">" ++ serializeNodes cs ++ "</button>") ++ tail =
          "<button" ++ " " ++ ("type=\"" ++ serializeButtonType ty ++ "\"" ++
            (if name.isEmpty then "" else " name=\"" ++ encodeHtml name ++ "\"") ++
            " class=\"s" ++ natToDec cls.val ++ "\">") ++
          (serializeNodes cs ++ ("</" ++ "button" ++ ">" ++ tail)) := by
        apply String.ext; simp [string_toList_append, List.append_assoc]
      rw [heq]
      apply hn.open_sp_prefix hn.no_fixed.2.2.2.2.1 hattrs
      apply serializeNodes_no_html5 hn cs
      exact hn.close_tag_prefix (by decide) htail
    | .actionButton href _ cls cs, tail, htail => by
      simp only [serializeNode]
      have hattrs : '<' ∉ ("href=\"" ++ encodeHtml href ++ "\" class=\"s" ++ natToDec cls.val ++ "\">").toList := by
        repeat' (with_reducible apply no_char_append)
        all_goals first | exact (encodeHtml_no_raw_tags href).1 | exact natToDec_no_lt _ | decide
      have heq : ("<a href=\"" ++ encodeHtml href ++ "\" class=\"s" ++ natToDec cls.val ++ "\">" ++ serializeNodes cs ++ "</a>") ++ tail =
          "<a" ++ " " ++ ("href=\"" ++ encodeHtml href ++ "\" class=\"s" ++ natToDec cls.val ++ "\">") ++
          (serializeNodes cs ++ ("</" ++ "a" ++ ">" ++ tail)) := by
        apply String.ext; simp [string_toList_append, List.append_assoc]
      rw [heq]
      apply hn.open_sp_prefix hn.no_fixed.2.2.1 hattrs
      apply serializeNodes_no_html5 hn cs
      exact hn.close_tag_prefix (by decide) htail
    | .img src _ alt w h cls, tail, htail => by
      simp only [serializeNode]
      rw [reassoc_img]
      have hattrs : '<' ∉ ("src=\"" ++ encodeHtml src ++ "\" alt=\"" ++ encodeHtml alt ++ "\"" ++
          (match w with | some n => " width=\"" ++ natToDec n ++ "\"" | none => "") ++
          (match h with | some n => " height=\"" ++ natToDec n ++ "\"" | none => "") ++
          " class=\"s" ++ natToDec cls.val ++ "\">").toList := by
        have hw : '<' ∉ (match w with | some n => " width=\"" ++ natToDec n ++ "\"" | none => "").toList := by
          cases w with
          | none => decide
          | some n =>
            repeat' (with_reducible apply no_char_append)
            all_goals first | exact natToDec_no_lt _ | decide
        have hh : '<' ∉ (match h with | some n => " height=\"" ++ natToDec n ++ "\"" | none => "").toList := by
          cases h with
          | none => decide
          | some n =>
            repeat' (with_reducible apply no_char_append)
            all_goals first | exact natToDec_no_lt _ | decide
        repeat' (with_reducible apply no_char_append)
        all_goals first | exact hw | exact hh | exact (encodeHtml_no_raw_tags _).1 | exact natToDec_no_lt _ | decide
      exact hn.open_sp_prefix hn.no_fixed.2.2.2.2.2.1 hattrs htail
    | .input ty name val title chk cls, tail, htail => by
      simp only [serializeNode]
      have hattrs : '<' ∉ ("type=\"" ++ serializeInputType ty ++ "\"" ++
          (if name.isEmpty then "" else " name=\"" ++ encodeHtml name ++ "\"") ++
          (if val.isEmpty && ty != .hidden && ty != .submit then "" else " value=\"" ++ encodeHtml val ++ "\"") ++
          (if title.isEmpty then "" else " title=\"" ++ encodeHtml title ++ "\"") ++
          (if chk && (ty == .checkbox || ty == .radio) then " checked" else "") ++
          " class=\"s" ++ natToDec cls.val ++ "\">").toList := by
        have hnm : '<' ∉ (if name.isEmpty then "" else " name=\"" ++ encodeHtml name ++ "\"").toList := by
          split
          · decide
          · repeat' (with_reducible apply no_char_append)
            all_goals first | exact (encodeHtml_no_raw_tags _).1 | decide
        have hvl : '<' ∉ (if val.isEmpty && ty != .hidden && ty != .submit then "" else " value=\"" ++ encodeHtml val ++ "\"").toList := by
          split
          · decide
          · repeat' (with_reducible apply no_char_append)
            all_goals first | exact (encodeHtml_no_raw_tags _).1 | decide
        have httl : '<' ∉ (if title.isEmpty then "" else " title=\"" ++ encodeHtml title ++ "\"").toList := by
          split
          · decide
          · repeat' (with_reducible apply no_char_append)
            all_goals first | exact (encodeHtml_no_raw_tags _).1 | decide
        have hchk : '<' ∉ (if chk && (ty == .checkbox || ty == .radio) then " checked" else "").toList := by
          cases chk <;> cases ty <;> decide
        repeat' (with_reducible apply no_char_append)
        all_goals first | exact hnm | exact hvl | exact httl | exact hchk | exact serializeInputType_no_lt ty | exact natToDec_no_lt _ | decide
      have heq : ("<input type=\"" ++ serializeInputType ty ++ "\"" ++
          (if name.isEmpty then "" else " name=\"" ++ encodeHtml name ++ "\"") ++
          (if val.isEmpty && ty != .hidden && ty != .submit then "" else " value=\"" ++ encodeHtml val ++ "\"") ++
          (if title.isEmpty then "" else " title=\"" ++ encodeHtml title ++ "\"") ++
          (if chk && (ty == .checkbox || ty == .radio) then " checked" else "") ++
          " class=\"s" ++ natToDec cls.val ++ "\">") ++ tail =
          "<input" ++ " " ++ ("type=\"" ++ serializeInputType ty ++ "\"" ++
            (if name.isEmpty then "" else " name=\"" ++ encodeHtml name ++ "\"") ++
            (if val.isEmpty && ty != .hidden && ty != .submit then "" else " value=\"" ++ encodeHtml val ++ "\"") ++
            (if title.isEmpty then "" else " title=\"" ++ encodeHtml title ++ "\"") ++
            (if chk && (ty == .checkbox || ty == .radio) then " checked" else "") ++
            " class=\"s" ++ natToDec cls.val ++ "\">") ++ tail := by
        apply String.ext; simp [string_toList_append, List.append_assoc]
      rw [heq]
      exact hn.open_sp_prefix hn.no_fixed.2.2.2.2.2.2.1 hattrs htail
    | .table cls al cp cs bdr wp wpx rows, tail, htail => by
      simp only [serializeNode]
      rw [reassoc_table]
      have hattrs : '<' ∉ ("class=\"s" ++ natToDec cls.val ++ "\"" ++ serializeTableAlign al ++
          " cellpadding=\"" ++ natToDec cp ++ "\" cellspacing=\"" ++ natToDec cs ++ "\"" ++
          (if bdr == 0 then "" else " border=\"" ++ natToDec bdr ++ "\"") ++
          (match wp with
           | some pct => " width=\"" ++ natToDec pct ++ "%\""
           | none => match wpx with | some px => if px > 0 then " width=\"" ++ natToDec px ++ "\"" else "" | none => "") ++
          ">\n").toList := by
        have hbdr : '<' ∉ (if bdr == 0 then "" else " border=\"" ++ natToDec bdr ++ "\"").toList := by
          split
          · decide
          · repeat' (with_reducible apply no_char_append)
            all_goals first | exact natToDec_no_lt _ | decide
        have hw : '<' ∉ (match wp with
           | some pct => " width=\"" ++ natToDec pct ++ "%\""
           | none => match wpx with | some px => if px > 0 then " width=\"" ++ natToDec px ++ "\"" else "" | none => "").toList := by
          cases wp with
          | some pct =>
            repeat' (with_reducible apply no_char_append)
            all_goals first | exact natToDec_no_lt _ | decide
          | none =>
            cases wpx with
            | none => decide
            | some px =>
              dsimp only; split
              · repeat' (with_reducible apply no_char_append)
                all_goals first | exact natToDec_no_lt _ | decide
              · decide
        repeat' (with_reducible apply no_char_append)
        all_goals first | exact hbdr | exact hw | exact serializeTableAlign_no_lt al | exact natToDec_no_lt _ | decide
      apply hn.open_sp_prefix hn.no_fixed.2.2.2.2.2.2.2.1 hattrs
      apply serializeRows_no_html5 hn rows
      exact hn.close_tag_prefix (by decide) (hn.no_lt_prefix (by decide) htail)
    | .disclosureTrigger wid io cls lbl, tail, htail => by
      simp only [serializeNode]
      let idStr := natToDec wid.val
      let marker := if io then "[-]" else "[+]"
      let ioJs := if io then "true" else "false"
      have hdiv_a : '<' ∉ ("class=\"s" ++ natToDec cls.val ++ "\">").toList := by
        repeat' (with_reducible apply no_char_append)
        all_goals first | exact natToDec_no_lt _ | decide
      have ha_a : '<' ∉ ("href=\"#\" class=\"w2k_trig\" onclick=\"return w2kToggle('w2k_p" ++ idStr ++ "','w2k_m" ++ idStr ++ "'," ++ ioJs ++ ");\">").toList := by
        have hio : '<' ∉ ioJs.toList := by dsimp only [ioJs]; cases io <;> decide
        repeat' (with_reducible apply no_char_append)
        all_goals first | exact hio | exact natToDec_no_lt _ | decide
      have hsp_a : '<' ∉ ("id=\"w2k_m" ++ idStr ++ "\" class=\"w2k_mark\">" ++ marker).toList := by
        have hmk : '<' ∉ marker.toList := by dsimp only [marker]; cases io <;> decide
        repeat' (with_reducible apply no_char_append)
        all_goals first | exact hmk | exact natToDec_no_lt _ | decide
      have heq :
          ("<div class=\"s" ++ natToDec cls.val ++ "\">" ++
            "<a href=\"#\" class=\"w2k_trig\" onclick=\"return w2kToggle('w2k_p" ++ idStr ++
            "','w2k_m" ++ idStr ++ "'," ++ ioJs ++ ");\">" ++
            "<span id=\"w2k_m" ++ idStr ++ "\" class=\"w2k_mark\">" ++ marker ++ "</span> " ++
            serializeNodes lbl ++ "</a></div>\n") ++ tail =
          "<div" ++ " " ++ ("class=\"s" ++ natToDec cls.val ++ "\">") ++
            ("<a" ++ " " ++ ("href=\"#\" class=\"w2k_trig\" onclick=\"return w2kToggle('w2k_p" ++ idStr ++ "','w2k_m" ++ idStr ++ "'," ++ ioJs ++ ");\">") ++
              ("<span" ++ " " ++ ("id=\"w2k_m" ++ idStr ++ "\" class=\"w2k_mark\">" ++ marker) ++
                ("</" ++ "span" ++ ">" ++ (" " ++
                  (serializeNodes lbl ++ ("</" ++ "a" ++ ">" ++ ("</" ++ "div" ++ ">" ++ ("\n" ++ tail)))))))) := by
        apply String.ext; simp [string_toList_append, List.append_assoc]
      rw [heq]
      apply hn.open_sp_prefix hn.no_fixed.2.2.2.2.2.2.2.2.2.2.1 hdiv_a
      apply hn.open_sp_prefix hn.no_fixed.2.2.1 ha_a
      apply hn.open_sp_prefix hn.no_fixed.2.2.2.2.2.2.2.2.2.2.2.1 hsp_a
      apply hn.close_tag_prefix (by decide)
      apply hn.no_lt_prefix (by decide)
      apply serializeNodes_no_html5 hn lbl
      apply hn.close_tag_prefix (by decide)
      exact hn.close_tag_prefix (by decide) (hn.no_lt_prefix (by decide) htail)
    | .disclosurePanel wid cls cs, tail, htail => by
      simp only [serializeNode]
      have hattrs : '<' ∉ ("id=\"w2k_p" ++ natToDec wid.val ++ "\" class=\"s" ++ natToDec cls.val ++ "\">").toList := by
        repeat' (with_reducible apply no_char_append)
        all_goals first | exact natToDec_no_lt _ | decide
      have heq : ("<div id=\"w2k_p" ++ natToDec wid.val ++ "\" class=\"s" ++ natToDec cls.val ++ "\">" ++ serializeNodes cs ++ "</div>\n") ++ tail =
          "<div" ++ " " ++ ("id=\"w2k_p" ++ natToDec wid.val ++ "\" class=\"s" ++ natToDec cls.val ++ "\">") ++
          (serializeNodes cs ++ ("</" ++ "div" ++ ">" ++ ("\n" ++ tail))) := by
        apply String.ext; simp [string_toList_append, List.append_assoc]
      rw [heq]
      apply hn.open_sp_prefix hn.no_fixed.2.2.2.2.2.2.2.2.2.2.1 hattrs
      apply serializeNodes_no_html5 hn cs
      exact hn.close_tag_prefix (by decide) (hn.no_lt_prefix (by decide) htail)
    | .tabTrigger wid idx cnt _ cls lbl, tail, htail => by
      simp only [serializeNode]
      have hattrs : '<' ∉ ("href=\"#\" id=\"w2k_t" ++ natToDec wid.val ++ "_t_" ++ natToDec idx ++
          "\" class=\"s" ++ natToDec cls.val ++ " w2k_tab\" onclick=\"return w2kTab('w2k_t" ++
          natToDec wid.val ++ "'," ++ natToDec cnt ++ "," ++ natToDec idx ++ ");\">").toList := by
        repeat' (with_reducible apply no_char_append)
        all_goals first | exact natToDec_no_lt _ | decide
      have heq : ("<a href=\"#\" id=\"w2k_t" ++ natToDec wid.val ++ "_t_" ++ natToDec idx ++
          "\" class=\"s" ++ natToDec cls.val ++ " w2k_tab\" onclick=\"return w2kTab('w2k_t" ++
          natToDec wid.val ++ "'," ++ natToDec cnt ++ "," ++ natToDec idx ++ ");\">" ++ serializeNodes lbl ++ "</a>") ++ tail =
          "<a" ++ " " ++ ("href=\"#\" id=\"w2k_t" ++ natToDec wid.val ++ "_t_" ++ natToDec idx ++
            "\" class=\"s" ++ natToDec cls.val ++ " w2k_tab\" onclick=\"return w2kTab('w2k_t" ++
            natToDec wid.val ++ "'," ++ natToDec cnt ++ "," ++ natToDec idx ++ ");\">") ++
          (serializeNodes lbl ++ ("</" ++ "a" ++ ">" ++ tail)) := by
        apply String.ext; simp [string_toList_append, List.append_assoc]
      rw [heq]
      apply hn.open_sp_prefix hn.no_fixed.2.2.1 hattrs
      apply serializeNodes_no_html5 hn lbl
      exact hn.close_tag_prefix (by decide) htail
    | .tabPanel wid idx cls cs, tail, htail => by
      simp only [serializeNode]
      have hattrs : '<' ∉ ("id=\"w2k_t" ++ natToDec wid.val ++ "_" ++ natToDec idx ++ "\" class=\"s" ++ natToDec cls.val ++ "\">").toList := by
        repeat' (with_reducible apply no_char_append)
        all_goals first | exact natToDec_no_lt _ | decide
      have heq : ("<div id=\"w2k_t" ++ natToDec wid.val ++ "_" ++ natToDec idx ++ "\" class=\"s" ++ natToDec cls.val ++ "\">" ++ serializeNodes cs ++ "</div>\n") ++ tail =
          "<div" ++ " " ++ ("id=\"w2k_t" ++ natToDec wid.val ++ "_" ++ natToDec idx ++ "\" class=\"s" ++ natToDec cls.val ++ "\">") ++
          (serializeNodes cs ++ ("</" ++ "div" ++ ">" ++ ("\n" ++ tail))) := by
        apply String.ext; simp [string_toList_append, List.append_assoc]
      rw [heq]
      apply hn.open_sp_prefix hn.no_fixed.2.2.2.2.2.2.2.2.2.2.1 hattrs
      apply serializeNodes_no_html5 hn cs
      exact hn.close_tag_prefix (by decide) (hn.no_lt_prefix (by decide) htail)

  private theorem serializeNodes_no_html5 {nc nw : Nat} {needle : String} (hn : Html5Needle needle) :
      ∀ (ns : List (Html401Node nc nw)) (tail : String),
        containsSubstr tail needle = false →
        containsSubstr (serializeNodes ns ++ tail) needle = false
    | [], tail, htail => by simpa [serializeNodes] using htail
    | n :: ns, tail, htail => by
      simp only [serializeNodes, String.append_assoc]
      exact serializeNode_no_html5 hn n _ (serializeNodes_no_html5 hn ns tail htail)

  private theorem serializeRow_no_html5 {nc nw : Nat} {needle : String} (hn : Html5Needle needle) :
      ∀ (r : Html401Row nc nw) (tail : String),
        containsSubstr tail needle = false →
        containsSubstr (serializeRow r ++ tail) needle = false
    | .mk cells, tail, htail => by
      simp only [serializeRow]
      have heq : ("<tr>" ++ serializeCells cells ++ "</tr>\n") ++ tail =
          "<tr" ++ ">" ++ (serializeCells cells ++ ("</" ++ "tr" ++ ">" ++ ("\n" ++ tail))) := by
        apply String.ext; simp [string_toList_append, List.append_assoc]
      rw [heq]
      apply hn.open_gt_prefix hn.no_fixed.2.2.2.2.2.2.2.2.1
      apply serializeCells_no_html5 hn cells
      exact hn.close_tag_prefix (by decide) (hn.no_lt_prefix (by decide) htail)

  private theorem serializeRows_no_html5 {nc nw : Nat} {needle : String} (hn : Html5Needle needle) :
      ∀ (rs : List (Html401Row nc nw)) (tail : String),
        containsSubstr tail needle = false →
        containsSubstr (serializeRows rs ++ tail) needle = false
    | [], tail, htail => by simpa [serializeRows] using htail
    | r :: rs, tail, htail => by
      simp only [serializeRows, String.append_assoc]
      exact serializeRow_no_html5 hn r _ (serializeRows_no_html5 hn rs tail htail)

  private theorem serializeCell_no_html5 {nc nw : Nat} {needle : String} (hn : Html5Needle needle) :
      ∀ (c : Html401Cell nc nw) (tail : String),
        containsSubstr tail needle = false →
        containsSubstr (serializeCell c ++ tail) needle = false
    | .mk col cls wp wpct ha va nw body, tail, htail => by
      simp only [serializeCell]
      rw [reassoc_td]
      have hattrs : '<' ∉ ("class=\"s" ++ natToDec cls.val ++ "\"" ++
          (match ha with | some a => " align=\"" ++ serializeHAlign a ++ "\"" | none => "") ++
          (match va with | .top => "" | _ => " valign=\"" ++ serializeVAlign va ++ "\"") ++
          (if col.val > 1 then " colspan=\"" ++ natToDec col.val ++ "\"" else "") ++
          (match wpct with
           | some pct => " width=\"" ++ natToDec pct ++ "%\""
           | none => match wp with | some w => if w > 0 then " width=\"" ++ natToDec w ++ "\"" else "" | none => "") ++
          (if nw then " nowrap" else "") ++ ">").toList := by
        have hha : '<' ∉ (match ha with | some a => " align=\"" ++ serializeHAlign a ++ "\"" | none => "").toList := by
          cases ha with | none => decide | some a => cases a <;> decide
        have hva : '<' ∉ (match va with | .top => "" | _ => " valign=\"" ++ serializeVAlign va ++ "\"").toList := by
          cases va <;> decide
        have hcs : '<' ∉ (if col.val > 1 then " colspan=\"" ++ natToDec col.val ++ "\"" else "").toList := by
          split
          · repeat' (with_reducible apply no_char_append)
            all_goals first | exact natToDec_no_lt _ | decide
          · decide
        have hwp : '<' ∉ (match wpct with
           | some pct => " width=\"" ++ natToDec pct ++ "%\""
           | none => match wp with | some w => if w > 0 then " width=\"" ++ natToDec w ++ "\"" else "" | none => "").toList := by
          cases wpct with
          | some pct =>
            repeat' (with_reducible apply no_char_append)
            all_goals first | exact natToDec_no_lt _ | decide
          | none =>
            cases wp with
            | none => decide
            | some w =>
              dsimp only; split
              · repeat' (with_reducible apply no_char_append)
                all_goals first | exact natToDec_no_lt _ | decide
              · decide
        have hnw : '<' ∉ (if nw then " nowrap" else "").toList := by cases nw <;> decide
        repeat' (with_reducible apply no_char_append)
        all_goals first | exact hha | exact hva | exact hcs | exact hwp | exact hnw | exact natToDec_no_lt _ | decide
      apply hn.open_sp_prefix hn.no_fixed.2.2.2.2.2.2.2.2.2.1 hattrs
      apply serializeNodes_no_html5 hn body
      exact hn.close_tag_prefix (by decide) htail

  private theorem serializeCells_no_html5 {nc nw : Nat} {needle : String} (hn : Html5Needle needle) :
      ∀ (cs : List (Html401Cell nc nw)) (tail : String),
        containsSubstr tail needle = false →
        containsSubstr (serializeCells cs ++ tail) needle = false
    | [], tail, htail => by simpa [serializeCells] using htail
    | c :: cs, tail, htail => by
      simp only [serializeCells, String.append_assoc]
      exact serializeCell_no_html5 hn c _ (serializeCells_no_html5 hn cs tail htail)
end

private theorem serialize_shell_reassoc (t c s bg b : String) :
    "<!DOCTYPE HTML PUBLIC \"-//W3C//DTD HTML 4.01 Transitional//EN\" \"http://www.w3.org/TR/html4/loose.dtd\">\n" ++
    "<html>\n<head>\n" ++
    "<meta http-equiv=\"Content-Type\" content=\"text/html; charset=us-ascii\">\n" ++
    "<meta name=\"generator\" content=\"html2000 (Lean 4 verified compiler)\">\n" ++
    "<title>" ++ t ++ "</title>\n" ++
    "<style type=\"text/css\">\n" ++
    c ++
    "</style>\n" ++
    s ++
    "</head>\n" ++
    "<body bgcolor=\"" ++ bg ++ "\">\n" ++
    b ++
    "\n</body>\n</html>\n" =
    "<!DOCTYPE" ++ " " ++ "HTML PUBLIC \"-//W3C//DTD HTML 4.01 Transitional//EN\" \"http://www.w3.org/TR/html4/loose.dtd\">\n" ++
    ("<html" ++ ">" ++ ("\n" ++
      ("<head" ++ ">" ++ ("\n" ++
        ("<meta" ++ " " ++ "http-equiv=\"Content-Type\" content=\"text/html; charset=us-ascii\">\n" ++
          ("<meta" ++ " " ++ "name=\"generator\" content=\"html2000 (Lean 4 verified compiler)\">\n" ++
            ("<title" ++ ">" ++ (t ++
              ("</" ++ "title" ++ ">" ++ ("\n" ++
                ("<style" ++ " " ++ "type=\"text/css\">\n" ++ (c ++
                  ("</" ++ "style" ++ ">" ++ ("\n" ++
                    (s ++
                     ("</" ++ "head" ++ ">" ++ ("\n" ++
                       ("<body" ++ " " ++ ("bgcolor=\"" ++ bg ++ "\">\n") ++
                         (b ++ ("\n" ++ ("</" ++ "body" ++ ">" ++ ("\n" ++ ("</" ++ "html" ++ ">" ++ "\n"))))))))))))))))))))))) := by
  have h1 : "<!DOCTYPE HTML PUBLIC \"-//W3C//DTD HTML 4.01 Transitional//EN\" \"http://www.w3.org/TR/html4/loose.dtd\">\n" =
      "<!DOCTYPE" ++ " " ++ "HTML PUBLIC \"-//W3C//DTD HTML 4.01 Transitional//EN\" \"http://www.w3.org/TR/html4/loose.dtd\">\n" := rfl
  have h2 : "<html>\n<head>\n" = "<html" ++ ">" ++ "\n" ++ "<head" ++ ">" ++ "\n" := rfl
  have h3 : "<meta http-equiv=\"Content-Type\" content=\"text/html; charset=us-ascii\">\n" =
      "<meta" ++ " " ++ "http-equiv=\"Content-Type\" content=\"text/html; charset=us-ascii\">\n" := rfl
  have h4 : "<meta name=\"generator\" content=\"html2000 (Lean 4 verified compiler)\">\n" =
      "<meta" ++ " " ++ "name=\"generator\" content=\"html2000 (Lean 4 verified compiler)\">\n" := rfl
  have h5 : "<title>" = "<title" ++ ">" := rfl
  have h6 : "</title>\n" = "</" ++ "title" ++ ">" ++ "\n" := rfl
  have h7 : "<style type=\"text/css\">\n" = "<style" ++ " " ++ "type=\"text/css\">\n" := rfl
  have h8 : "</style>\n" = "</" ++ "style" ++ ">" ++ "\n" := rfl
  have h9 : "</head>\n" = "</" ++ "head" ++ ">" ++ "\n" := rfl
  have h10 : "<body bgcolor=\"" = "<body" ++ " " ++ "bgcolor=\"" := rfl
  have h11 : "\n</body>\n</html>\n" = "\n" ++ "</" ++ "body" ++ ">" ++ "\n" ++ "</" ++ "html" ++ ">" ++ "\n" := rfl
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  simp only [String.append_assoc]

private theorem serialize_doc_no_html5 (doc : Html401Doc) {needle : String} (hn : Html5Needle needle) :
    containsSubstr (serialize doc) needle = false := by
  unfold serialize; dsimp only
  have htail_end : containsSubstr ("\n" ++ ("</" ++ "body" ++ ">" ++ ("\n" ++ ("</" ++ "html" ++ ">" ++ "\n")))) needle = false := by
    apply hn.no_lt_prefix (by decide)
    apply hn.close_tag_prefix (by decide)
    apply hn.no_lt_prefix (by decide)
    apply hn.close_tag_prefix (by decide)
    exact containsSubstr_false_of_char_not_mem hn.lt_mem (by decide)
  have hbody : containsSubstr ("<body" ++ " " ++ ("bgcolor=\"" ++ rgbToHex doc.bodyBg ++ "\">\n") ++
      (serializeNodes doc.body ++ ("\n" ++ ("</" ++ "body" ++ ">" ++ ("\n" ++ ("</" ++ "html" ++ ">" ++ "\n")))))) needle = false := by
    apply hn.open_sp_prefix hn.no_fixed.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · repeat' (with_reducible apply no_char_append)
      all_goals first | exact rgbToHex_no_char _ '<' (by decide) (by decide) | decide
    · exact serializeNodes_no_html5 hn doc.body _ htail_end
  have hhead_close : containsSubstr ("</" ++ "head" ++ ">" ++ ("\n" ++
      ("<body" ++ " " ++ ("bgcolor=\"" ++ rgbToHex doc.bodyBg ++ "\">\n") ++
        (serializeNodes doc.body ++ ("\n" ++ ("</" ++ "body" ++ ">" ++ ("\n" ++ ("</" ++ "html" ++ ">" ++ "\n")))))))) needle = false :=
    hn.close_tag_prefix (by decide) (hn.no_lt_prefix (by decide) hbody)
  have hscript : containsSubstr
      ((if doc.microJS.widgets.isEmpty then ""
        else "<script type=\"text/javascript\">\n" ++ emitMicroJS doc.microJS ++ "\n</script>\n") ++
       ("</" ++ "head" ++ ">" ++ ("\n" ++
         ("<body" ++ " " ++ ("bgcolor=\"" ++ rgbToHex doc.bodyBg ++ "\">\n") ++
           (serializeNodes doc.body ++ ("\n" ++ ("</" ++ "body" ++ ">" ++ ("\n" ++ ("</" ++ "html" ++ ">" ++ "\n"))))))))) needle = false := by
    split
    · simpa using hhead_close
    · rename_i hne_w
      have heq_s : ("<script type=\"text/javascript\">\n" ++ emitMicroJS doc.microJS ++ "\n</script>\n") ++
          ("</" ++ "head" ++ ">" ++ ("\n" ++
            ("<body" ++ " " ++ ("bgcolor=\"" ++ rgbToHex doc.bodyBg ++ "\">\n") ++
              (serializeNodes doc.body ++ ("\n" ++ ("</" ++ "body" ++ ">" ++ ("\n" ++ ("</" ++ "html" ++ ">" ++ "\n")))))))) =
          "<script" ++ " " ++ "type=\"text/javascript\">\n" ++
          (emitMicroJS doc.microJS ++ String.singleton '\n' ++
            ("</" ++ "script" ++ ">" ++ ("\n" ++
              ("</" ++ "head" ++ ">" ++ ("\n" ++
                ("<body" ++ " " ++ ("bgcolor=\"" ++ rgbToHex doc.bodyBg ++ "\">\n") ++
                  (serializeNodes doc.body ++ ("\n" ++ ("</" ++ "body" ++ ">" ++ ("\n" ++ ("</" ++ "html" ++ ">" ++ "\n"))))))))))) := by
        apply String.ext; simp [string_toList_append, List.append_assoc, String.singleton]
      rw [heq_s]
      apply hn.open_sp_prefix hn.no_fixed.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
      apply containsSubstr_append_sep hn.ne_nil hn.no_nl
      · unfold emitMicroJS; simp only [hne_w, ↓reduceIte]; exact hn.no_microjs
      · exact hn.close_tag_prefix (by decide) (hn.no_lt_prefix (by decide) hhead_close)
  rw [serialize_shell_reassoc]
  apply hn.open_sp_prefix hn.no_fixed.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  apply hn.open_gt_prefix hn.no_fixed.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply hn.no_lt_prefix (by decide)
  apply hn.open_gt_prefix hn.no_fixed.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply hn.no_lt_prefix (by decide)
  apply hn.open_sp_prefix hn.no_fixed.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  apply hn.open_sp_prefix hn.no_fixed.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  apply hn.open_gt_prefix hn.no_fixed.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply hn.no_lt_prefix (encodeHtml_no_raw_tags doc.title).1
  apply hn.close_tag_prefix (by decide)
  apply hn.no_lt_prefix (by decide)
  apply hn.open_sp_prefix hn.no_fixed.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  apply hn.no_lt_prefix (serializeCss_no_lt doc)
  exact hn.close_tag_prefix (by decide) (hn.no_lt_prefix (by decide) hscript)

private def mkHtml5Needle (needle : String) (rest : List Char)
    (h1 : rest ≠ []) (h2 : needle.toList = '<' :: rest)
    (h3 : ' ' ∉ needle.toList) (h4 : '>' ∉ needle.toList)
    (h5 : '/' ∉ needle.toList) (h6 : '\n' ∉ needle.toList)
    (h7 : ∀ t : Html401ContainerTag, containsSubstr ("<" ++ serializeTagName t) needle = false)
    (h8 :
      containsSubstr "<br" needle = false ∧
      containsSubstr "<hr" needle = false ∧
      containsSubstr "<a" needle = false ∧
      containsSubstr "<form" needle = false ∧
      containsSubstr "<button" needle = false ∧
      containsSubstr "<img" needle = false ∧
      containsSubstr "<input" needle = false ∧
      containsSubstr "<table" needle = false ∧
      containsSubstr "<tr" needle = false ∧
      containsSubstr "<td" needle = false ∧
      containsSubstr "<div" needle = false ∧
      containsSubstr "<span" needle = false ∧
      containsSubstr "<!DOCTYPE" needle = false ∧
      containsSubstr "<html" needle = false ∧
      containsSubstr "<head" needle = false ∧
      containsSubstr "<meta" needle = false ∧
      containsSubstr "<title" needle = false ∧
      containsSubstr "<style" needle = false ∧
      containsSubstr "<script" needle = false ∧
      containsSubstr "<body" needle = false)
    (h9 : microJSLines.all (fun line => !containsSubstr line needle) = true) :
    Html5Needle needle := by
  refine ⟨rest, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  have hne : needle.toList ≠ [] := by rw [h2]; exact List.cons_ne_nil _ _
  have hjoin : ∀ (xs : List String),
      xs.all (fun s => !containsSubstr s needle) = true →
      containsSubstr (joinLines xs) needle = false := by
    intro xs hall
    induction xs with
    | nil =>
      unfold joinLines containsSubstr
      rw [h2]; rfl
    | cons s ss ih =>
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hall
      cases ss with
      | nil => exact hall.1
      | cons s2 ss2 =>
        have hrest := ih hall.2
        unfold joinLines containsSubstr
        have happ : (s ++ "\n" ++ joinLines (s2 :: ss2)).toList =
            s.toList ++ '\n' :: (joinLines (s2 :: ss2)).toList := by
          simp [string_toList_append]
        rw [happ, listContainsSublist_append_sep_pub hne h6]
        unfold containsSubstr at hall hrest
        rw [hall.1, hrest]; rfl
  exact hjoin microJSLines h9

/--
Theorem 22 (HTML 4.01 Tag-Whitelist Safety): `serialize (compile doc)` never emits any
HTML5-only element tag (`<header`, `<nav`, `<main`, `<article`, `<section`, `<aside`,
`<footer`, `<details`, `<summary`, `<video`, `<audio`, `<canvas`, `<svg`, `<figure`,
`<figcaption`, `<mark`, `<time`).
-/
theorem serialize_no_html5_tags (doc : ModernDoc) :
    containsSubstr (serialize (compile doc)) "<header" = false ∧
    containsSubstr (serialize (compile doc)) "<nav" = false ∧
    containsSubstr (serialize (compile doc)) "<main" = false ∧
    containsSubstr (serialize (compile doc)) "<article" = false ∧
    containsSubstr (serialize (compile doc)) "<section" = false ∧
    containsSubstr (serialize (compile doc)) "<aside" = false ∧
    containsSubstr (serialize (compile doc)) "<footer" = false ∧
    containsSubstr (serialize (compile doc)) "<details" = false ∧
    containsSubstr (serialize (compile doc)) "<summary" = false ∧
    containsSubstr (serialize (compile doc)) "<video" = false ∧
    containsSubstr (serialize (compile doc)) "<audio" = false ∧
    containsSubstr (serialize (compile doc)) "<canvas" = false ∧
    containsSubstr (serialize (compile doc)) "<svg" = false ∧
    containsSubstr (serialize (compile doc)) "<figure" = false ∧
    containsSubstr (serialize (compile doc)) "<figcaption" = false ∧
    containsSubstr (serialize (compile doc)) "<mark" = false ∧
    containsSubstr (serialize (compile doc)) "<time" = false := by
  have mk (s : String) (r : List Char)
      (h1 : r ≠ []) (h2 : s.toList = '<' :: r)
      (h3 : ' ' ∉ s.toList) (h4 : '>' ∉ s.toList)
      (h5 : '/' ∉ s.toList) (h6 : '\n' ∉ s.toList)
      (h7 : ∀ t : Html401ContainerTag, containsSubstr ("<" ++ serializeTagName t) s = false)
      (h8 :
        containsSubstr "<br" s = false ∧ containsSubstr "<hr" s = false ∧
        containsSubstr "<a" s = false ∧ containsSubstr "<form" s = false ∧
        containsSubstr "<button" s = false ∧ containsSubstr "<img" s = false ∧
        containsSubstr "<input" s = false ∧ containsSubstr "<table" s = false ∧
        containsSubstr "<tr" s = false ∧ containsSubstr "<td" s = false ∧
        containsSubstr "<div" s = false ∧ containsSubstr "<span" s = false ∧
        containsSubstr "<!DOCTYPE" s = false ∧ containsSubstr "<html" s = false ∧
        containsSubstr "<head" s = false ∧ containsSubstr "<meta" s = false ∧
        containsSubstr "<title" s = false ∧ containsSubstr "<style" s = false ∧
        containsSubstr "<script" s = false ∧ containsSubstr "<body" s = false)
      (h9 : microJSLines.all (fun line => !containsSubstr line s) = true) :
      containsSubstr (serialize (compile doc)) s = false :=
    serialize_doc_no_html5 (compile doc) (mkHtml5Needle s r h1 h2 h3 h4 h5 h6 h7 h8 h9)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mk "<header" "header".toList (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun t => by cases t <;> decide) (by decide) (by decide)
  · exact mk "<nav" "nav".toList (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun t => by cases t <;> decide) (by decide) (by decide)
  · exact mk "<main" "main".toList (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun t => by cases t <;> decide) (by decide) (by decide)
  · exact mk "<article" "article".toList (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun t => by cases t <;> decide) (by decide) (by decide)
  · exact mk "<section" "section".toList (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun t => by cases t <;> decide) (by decide) (by decide)
  · exact mk "<aside" "aside".toList (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun t => by cases t <;> decide) (by decide) (by decide)
  · exact mk "<footer" "footer".toList (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun t => by cases t <;> decide) (by decide) (by decide)
  · exact mk "<details" "details".toList (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun t => by cases t <;> decide) (by decide) (by decide)
  · exact mk "<summary" "summary".toList (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun t => by cases t <;> decide) (by decide) (by decide)
  · exact mk "<video" "video".toList (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun t => by cases t <;> decide) (by decide) (by decide)
  · exact mk "<audio" "audio".toList (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun t => by cases t <;> decide) (by decide) (by decide)
  · exact mk "<canvas" "canvas".toList (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun t => by cases t <;> decide) (by decide) (by decide)
  · exact mk "<svg" "svg".toList (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun t => by cases t <;> decide) (by decide) (by decide)
  · exact mk "<figure" "figure".toList (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun t => by cases t <;> decide) (by decide) (by decide)
  · exact mk "<figcaption" "figcaption".toList (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun t => by cases t <;> decide) (by decide) (by decide)
  · exact mk "<mark" "mark".toList (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun t => by cases t <;> decide) (by decide) (by decide)
  · exact mk "<time" "time".toList (by decide) rfl (by decide) (by decide) (by decide) (by decide) (fun t => by cases t <;> decide) (by decide) (by decide)

end Html2000
