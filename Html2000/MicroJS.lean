import Html2000.Basic

namespace Html2000

/-! ### Verified Micro-JS (ECMAScript 3 / DOM0) Widget Language -/

/-- Supported Year 2000 interactive widget kinds. -/
inductive WidgetKind where
  | disclosure (initialOpen : Bool)
  | tabGroup (count : Nat) (initialActive : Fin count)
  deriving DecidableEq, Repr

/-- Widget specification with a unique numeric ID. -/
structure WidgetSpec where
  id : Nat
  kind : WidgetKind
  deriving DecidableEq, Repr

/-- Micro-JS program attached to a compiled HTML 4.01 document. -/
structure MicroProgram where
  widgets : Array WidgetSpec
  deriving DecidableEq, Repr

namespace MicroProgram

def empty : MicroProgram := ⟨#[]⟩

end MicroProgram

/-! ### Formal Operational Semantics -/

/-- Abstract DOM visibility state mapping panel IDs to visibility (`true` = shown). -/
abbrev DomState := Nat → Bool

/-- User interaction events supported by the Micro-JS runtime. -/
inductive MicroAction where
  | toggleDisclosure (panelId : Nat)
  | selectTab (baseId count : Nat) (active : Fin count)
  deriving DecidableEq, Repr

/-- Exact state-transition semantics of Micro-JS actions. -/
def evalAction (act : MicroAction) (st : DomState) : DomState :=
  match act with
  | .toggleDisclosure panelId =>
    fun i => if i == panelId then !(st i) else st i
  | .selectTab baseId count active =>
    fun i =>
      if baseId ≤ i ∧ i < baseId + count then
        i == baseId + active.val
      else
        st i

theorem toggleDisclosure_involutive (panelId : Nat) (st : DomState) :
    evalAction (.toggleDisclosure panelId) (evalAction (.toggleDisclosure panelId) st) = st := by
  funext i
  simp only [evalAction]
  split <;> simp

theorem toggleDisclosure_frame (panelId otherId : Nat) (h : otherId ≠ panelId) (st : DomState) :
    evalAction (.toggleDisclosure panelId) st otherId = st otherId := by
  simp [evalAction, h]

theorem selectTab_exclusive (baseId count : Nat) (active : Fin count) (st : DomState) :
    evalAction (.selectTab baseId count active) st (baseId + active.val) = true ∧
    ∀ j : Nat, j < count → j ≠ active.val →
      evalAction (.selectTab baseId count active) st (baseId + j) = false := by
  constructor
  · have hlt : baseId + active.val < baseId + count := Nat.add_lt_add_left active.isLt baseId
    have hle : baseId ≤ baseId + active.val := Nat.le_add_right baseId active.val
    simp [evalAction, hle, hlt]
  · intro j hj hne
    have hlt : baseId + j < baseId + count := Nat.add_lt_add_left hj baseId
    have hle : baseId ≤ baseId + j := Nat.le_add_right baseId j
    have hneq : baseId + j ≠ baseId + active.val := by omega
    simp [evalAction, hle, hlt, hneq]

theorem selectTab_frame (baseId count : Nat) (active : Fin count) (otherId : Nat)
    (hout : otherId < baseId ∨ baseId + count ≤ otherId) (st : DomState) :
    evalAction (.selectTab baseId count active) st otherId = st otherId := by
  have hnot : ¬ (baseId ≤ otherId ∧ otherId < baseId + count) := by omega
  simp [evalAction, hnot]

/-! ### Verified ES3 Emitter (IE 4/5+, Netscape 6+, Opera 5+) -/

/-- Join lines with `'\n'`. -/
def joinLines : List String → String
  | [] => ""
  | [s] => s
  | s :: ss => s ++ "\n" ++ joinLines ss

/-- Pure ECMAScript 3 / DOM0 runtime lines wrapped in classic HTML comment shields. -/
def microJSLines : List String :=
  [ "<!--"
  , "function w2kGet(id) {"
  , "  if (document.getElementById) { return document.getElementById(id); }"
  , "  if (document.all) { return document.all[id]; }"
  , "  return null;"
  , "}"
  , "var w2kOpen = {};"
  , "function w2kToggle(pId, mId, initOpen) {"
  , "  var p = w2kGet(pId);"
  , "  var m = w2kGet(mId);"
  , "  if (!p) { return false; }"
  , "  var cur = (typeof w2kOpen[pId] == 'boolean') ? w2kOpen[pId] : initOpen;"
  , "  var next = !cur;"
  , "  w2kOpen[pId] = next;"
  , "  p.style.display = next ? 'block' : 'none';"
  , "  if (m) { m.innerHTML = next ? '[-]' : '[+]'; }"
  , "  return false;"
  , "}"
  , "function w2kTab(baseId, count, active) {"
  , "  var i;"
  , "  for (i = 0; i < count; i++) {"
  , "    var p = w2kGet(baseId + '_' + i);"
  , "    var t = w2kGet(baseId + '_t_' + i);"
  , "    if (p) { p.style.display = (i == active) ? 'block' : 'none'; }"
  , "    if (t) {"
  , "      t.style.fontWeight = (i == active) ? 'bold' : 'normal';"
  , "      t.style.borderBottom = (i == active) ? '2px solid #003399' : 'none';"
  , "    }"
  , "  }"
  , "  return false;"
  , "}"
  , "//-->"
  ]

def microJSRuntime : String := joinLines microJSLines

/-- Emit the Micro-JS ES3 script body. Emits `""` when no widgets are present. -/
def emitMicroJS (prog : MicroProgram) : String :=
  if prog.widgets.isEmpty then "" else microJSRuntime

/-! ### Line-compositional Proofs (fast, zero `maxRecDepth` overrides) -/

theorem isAsciiString_joinLines {xs : List String} (h : ∀ s ∈ xs, isAsciiString s) :
    isAsciiString (joinLines xs) := by
  induction xs with
  | nil => exact isAsciiString_empty
  | cons s ss ih =>
    cases ss with
    | nil => exact h s (List.Mem.head [])
    | cons s2 ss2 =>
      unfold joinLines
      apply isAsciiString_append
      · apply isAsciiString_append
        · exact h s (List.Mem.head _)
        · exact isAsciiString_of_bool (by decide)
      · exact ih (fun x hx => h x (List.Mem.tail s hx))

private theorem listStartsWith_append_sep {xs ys needle : List Char} {sep : Char}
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

private theorem listContainsSublist_append_sep {xs ys needle : List Char} {sep : Char}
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
    have hsw := listStartsWith_append_sep (xs := x :: xs) (ys := ys) hsep
    simp only [List.cons_append] at hsw
    simp only [List.cons_append, listContainsSublist, hsw, ih, Bool.or_assoc]

private theorem containsSubstr_joinLines_false {xs : List String} {needle : String}
    (hne : needle.toList ≠ []) (hnl : '\n' ∉ needle.toList)
    (hall : xs.all (fun s => !containsSubstr s needle) = true) :
    containsSubstr (joinLines xs) needle = false := by
  induction xs with
  | nil =>
    unfold joinLines containsSubstr
    cases h : needle.toList with
    | nil => exact absurd h hne
    | cons _ _ => rfl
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
      rw [happ, listContainsSublist_append_sep hne hnl]
      unfold containsSubstr at hall hrest
      rw [hall.1, hrest]
      rfl

theorem microJSRuntime_isAscii : isAsciiString microJSRuntime := by
  apply isAsciiString_joinLines
  intro s hs
  apply isAsciiString_of_bool
  have hall : microJSLines.all isAsciiStringBool = true := by decide
  rw [List.all_eq_true] at hall
  exact hall s hs

theorem emitMicroJS_isAscii (prog : MicroProgram) : isAsciiString (emitMicroJS prog) := by
  unfold emitMicroJS
  split
  · exact isAsciiString_empty
  · exact microJSRuntime_isAscii

theorem emitMicroJS_no_script_breakout (prog : MicroProgram) :
    containsSubstr (emitMicroJS prog) "</" = false := by
  unfold emitMicroJS
  split
  · decide
  · exact containsSubstr_joinLines_false (by decide) (by decide) (by decide)

theorem emitMicroJS_es3_only (prog : MicroProgram) :
    containsSubstr (emitMicroJS prog) "const " = false ∧
    containsSubstr (emitMicroJS prog) "let " = false ∧
    containsSubstr (emitMicroJS prog) "=>" = false ∧
    containsSubstr (emitMicroJS prog) "eval(" = false := by
  unfold emitMicroJS
  split
  · decide
  · exact ⟨ containsSubstr_joinLines_false (by decide) (by decide) (by decide)
          , containsSubstr_joinLines_false (by decide) (by decide) (by decide)
          , containsSubstr_joinLines_false (by decide) (by decide) (by decide)
          , containsSubstr_joinLines_false (by decide) (by decide) (by decide) ⟩

end Html2000
