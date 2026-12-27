import ExactTests1796

/-! Descent of the total elements of a group in the W-name semantics.
A section is coded by its equalities to the children of the actual carrier name.
The types of the codes are small even though the collection of names is large. -/
noncomputable section
namespace FixedCardinal.SectionHost
open Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
abbrev W := Name C.{u}

structure WGroup where
  carrier : W.{u}
  unit : W.{u}
  prod : W.{u} → W.{u} → W.{u}
  inv : W.{u} → W.{u}
  one : mem unit carrier = ⊤
  closed : ∀ x y, mem x carrier ⊓ mem y carrier ≤ mem (prod x y) carrier
  iclosed : ∀ x, mem x carrier ≤ mem (inv x) carrier
  cong : ∀ x y z w, beq x y ⊓ beq z w ≤ beq (prod x z) (prod y w)
  icong : ∀ x y, beq x y ≤ beq (inv x) (inv y)
  assoc : ∀ x y z, mem x carrier ⊓ mem y carrier ⊓ mem z carrier ≤
    beq (prod (prod x y) z) (prod x (prod y z))
  left : ∀ x, mem x carrier ≤ beq (prod unit x) x
  right : ∀ x, mem x carrier ≤ beq (prod x unit) x
  cancel : ∀ x, mem x carrier ≤ beq (prod (inv x) x) unit

namespace WGroup
variable (M : WGroup.{u})

abbrev Full := {x : W.{u} // mem x M.carrier = ⊤}
def trace (x : M.Full) (i : M.carrier.idx) : C.{u} :=
  M.carrier.weight i ⊓ beq x.val (M.carrier.item i)

theorem trace_eq (x y : M.Full) : M.trace x = M.trace y ↔ ⊤ ≤ beq x.val y.val := by
  constructor
  · intro e
    have all : ⊤ ≤ ⨆ i, M.trace x i := x.property.ge
    refine all.trans (iSup_le fun i => ?_)
    exact (le_inf inf_le_right ((congrFun e i).le.trans (inf_le_right.trans_eq
      (beq_symm _ _)))).trans (beq_trans _ _ _)
  · intro h
    funext i
    exact le_antisymm
      (le_inf inf_le_left ((le_inf (le_top.trans (h.trans_eq (beq_symm _ _)))
        inf_le_right).trans (beq_trans _ _ _)))
      (le_inf inf_le_left ((le_inf (le_top.trans h) inf_le_right).trans (beq_trans _ _ _)))

def Section := ↥(Set.range M.trace)
def repr (x : M.Section) : M.Full := x.property.choose
def pack (x : M.Full) : M.Section := ⟨M.trace x, x, rfl⟩

theorem repr_eq (x : M.Full) : ⊤ ≤ beq (M.repr (M.pack x)).val x.val :=
  (M.trace_eq _ _).mp (M.pack x).property.choose_spec

theorem ext (x y : M.Section) (h : ⊤ ≤ beq (M.repr x).val (M.repr y).val) : x = y := by
  apply Subtype.ext
  exact x.property.choose_spec.symm.trans (((M.trace_eq _ _).mpr h).trans y.property.choose_spec)

def val (x : M.Section) : W.{u} := (M.repr x).val

@[simp] theorem full (x : M.Section) : mem (M.val x) M.carrier = ⊤ := (M.repr x).property

instance : One M.Section := ⟨M.pack ⟨M.unit,M.one⟩⟩
instance : Mul M.Section := ⟨fun x y =>
  M.pack ⟨M.prod (M.val x) (M.val y),top_unique (by
    simpa only [M.full,inf_top_eq] using M.closed (M.val x) (M.val y))⟩⟩
instance : Inv M.Section := ⟨fun x => M.pack ⟨M.inv (M.val x),top_unique
    ((M.full x).ge.trans (M.iclosed _))⟩⟩

theorem one_val : ⊤ ≤ beq (M.val 1) M.unit := M.repr_eq _
theorem mul_val (x y : M.Section) : ⊤ ≤ beq (M.val (x*y)) (M.prod (M.val x) (M.val y)) :=
  M.repr_eq _
theorem inv_val (x : M.Section) : ⊤ ≤ beq (M.val x⁻¹) (M.inv (M.val x)) := M.repr_eq _

lemma sym {x y : W.{u}} (h : ⊤ ≤ beq x y) : ⊤ ≤ beq y x := h.trans_eq (beq_symm _ _)
lemma trans {x y z : W.{u}} (h : ⊤ ≤ beq x y) (g : ⊤ ≤ beq y z) :
    ⊤ ≤ beq x z := (le_inf h g).trans (beq_trans _ _ _)
lemma refl (x : W.{u}) : ⊤ ≤ beq x x := (beq_refl x).ge

theorem map_val {a b : M.Section} {x y : W.{u}} (ha : ⊤ ≤ beq (M.val a) x)
    (hb : ⊤ ≤ beq (M.val b) y) : ⊤ ≤ beq (M.val (a*b)) (M.prod x y) :=
  trans (M.mul_val _ _) ((le_inf ha hb).trans (M.cong _ _ _ _))

instance : Group M.Section where
  mul_assoc a b c := M.ext _ _ (trans (M.map_val (M.mul_val a b) (refl (M.val c)))
    (trans ((le_inf (le_inf (M.full a).ge (M.full b).ge) (M.full c).ge).trans (M.assoc _ _ _))
      (sym (M.map_val (refl (M.val a)) (M.mul_val b c)))))
  one_mul a := M.ext _ _ (trans (M.map_val M.one_val (refl (M.val a)))
    ((M.full a).ge.trans (M.left _)))
  mul_one a := M.ext _ _ (trans (M.map_val (refl (M.val a)) M.one_val)
    ((M.full a).ge.trans (M.right _)))
  inv_mul_cancel a := M.ext _ _ (trans (M.map_val (M.inv_val a) (refl (M.val a)))
    (trans ((M.full a).ge.trans (M.cancel _)) (sym M.one_val)))

/-- Totalize a partial name on precisely its membership value. -/
theorem extend (x : W.{u}) : ∃ a : M.Section, mem x M.carrier ≤ beq x (M.val a) := by
  let b := mem x M.carrier
  let d (i : ULift.{u} Bool) := if i.down then b else bᶜ
  let t (i : ULift.{u} Bool) := if i.down then x else M.unit
  have hd : Pairwise (fun i j => Disjoint (d i) (d j)) := by
    rintro ⟨i⟩ ⟨j⟩ ne
    cases i <;> cases j <;> simp_all only [d, ↓reduceIte, Bool.false_eq_true,
      disjoint_compl_left, disjoint_compl_right, ne_eq, not_true_eq_false]
  let m := Cohen.mix d t
  have h : b ≤ beq m x := Cohen.mix_eq_on d t hd ⟨true⟩
  have k : bᶜ ≤ beq m M.unit := Cohen.mix_eq_on d t hd ⟨false⟩
  have hm : mem m M.carrier = ⊤ := by
    refine top_unique (BV.split b ?_ ?_)
    · exact inf_le_right.trans ((le_inf (h.trans_eq (beq_symm _ _)) le_rfl).trans
        (mem_congr_item _ _ _))
    · exact inf_le_right.trans ((le_inf (k.trans_eq (beq_symm _ _))
        (le_top.trans M.one.ge)).trans (mem_congr_item _ _ _))
  let g : M.Full := ⟨m,hm⟩
  exact ⟨M.pack g,(le_inf (h.trans_eq (beq_symm _ _))
    (le_top.trans (sym (M.repr_eq g)))).trans (beq_trans _ _ _)⟩

end WGroup
end FixedCardinal.SectionHost
