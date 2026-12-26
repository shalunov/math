import Predicates1645
import Ambient1645

/-! A countable diagram on each initial segment. Equal histories
agree at all earlier indices and on every formula in the segment. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645.History
open Set Cardinal IU1631 IU1632
open scoped Classical
universe u
variable {B R I X D : Type u} [CompleteBooleanAlgebra B] {a κ : Cardinal.{u}}
  (A : R → (I → X) → Prop) (e : Eval B D)
abbrev Row (D : Type u) (a : Cardinal.{u}) (X : Type u) := D → Color a → X
abbrev Label (a κ : Cardinal.{u}) := Color a × Color κ

def view (x : Row D a X) (i : Color a) (f : Language A (Iic i)) : B :=
  e.run {d | f.val fun j => x d j.val}

structure HistoryMap (a κ : Cardinal.{u}) where
  tag : Row D a X → Color a → Label a κ
  height : ∀ x i, (tag x i).1 = i
  back : ∀ {x y i}, tag x i = tag y i → ∀ j ≤ i, tag x j = tag y j
  same : ∀ {x y i}, tag x i = tag y i → view A e x i = view A e y i

theorem available [Countable R] [Finite I] (ha : ℵ₀ ≤ a) (h : a ≤ ℵ₁)
    (hk : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ) (hs : #B ≤ κ) :
    Nonempty (HistoryMap A e a κ) := by
  have cnt (i : Color a) : Countable (Iic i) := by
    have h1 := Cardinal.mk_Iic_lt i (by rw [mk_ord_toType]; exact (Ordinal.type_toType _).symm)
      (by rwa [mk_ord_toType])
    rw [mk_ord_toType] at h1
    exact mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp (h1.trans_le h))
  have sizes (i : Color a) : #(Language A (Iic i) → B) ≤ #(Color κ) := by
    have := cnt i
    have := language_count A (Iic i)
    rw [mk_arrow,lift_id,lift_id,mk_ord_toType]
    exact (power_le_power_right hs).trans ((power_le_power_left
      (aleph0_pos.trans_le hk).ne' mk_le_aleph0).trans_eq hp)
  let code := fun i => ((Cardinal.le_def _ _).mp (sizes i)).some
  let tag (x : Row D a X) (i : Color a) := (i,code i (view A e x i))
  have same {x y : Row D a X} {i : Color a} (hxy : tag x i = tag y i) :
      view A e x i = view A e y i := (code i).injective (congrArg Prod.snd hxy)
  refine ⟨tag,fun _ _ => rfl,?_,same⟩
  intro x y i hxy j hj
  have hj' : view A e x j = view A e y j := by
    funext f
    let k : Iic j → Iic i := fun z => ⟨z.val,z.property.trans hj⟩
    exact congrFun (same hxy) ⟨pull k f.val,Language.subst f.property k⟩
  simp only [tag,hj']

abbrev Demand (A : R → (I → X) → Prop) (D : Type u) (a : Cardinal.{u}) :=
  Row D a X × (Σ s : Finset (Color a), Language A (↥s))

namespace Demand
variable {A e}
variable (h : HistoryMap A e a κ) (r : Demand A D a)
def event : Set D := {d | r.2.2.val fun i => r.1 d i.val}
def result (w : Label a κ → X) : Prop := r.2.2.val fun i => w (h.tag r.1 i.val)
def uses (l : Label a κ) : Prop := ∃ i ∈ r.2.1, h.tag r.1 i = l
def inside (s : Finset (Label a κ)) : Prop := ∀ i ∈ r.2.1, h.tag r.1 i ∈ s

theorem copy {l : Label a κ} {s : Finset (Label a κ)} (hm : ∀ z ∈ s, z.1 ≤ l.1)
    {x : Row D a X} (hx : h.tag x l.1 = l)
    (hs : inside h r s) (hl : uses h r l) :
    (∀ i ∈ r.2.1, h.tag x i = h.tag r.1 i) ∧
    e.run (event r) = e.run {d | r.2.2.val fun j => x d j.val} := by
  have ht (i) (hi : i ∈ r.2.1) : i ≤ l.1 := (h.height _ i).symm.trans_le (hm _ (hs i hi))
  obtain ⟨i,_,hi⟩ := hl
  have hh : l.1 = i := (congrArg Prod.fst hi.symm).trans (h.height _ _)
  have he : h.tag x l.1 = h.tag r.1 l.1 := hx.trans (by rw [hh]; exact hi.symm)
  let k : ↥r.2.1 → Iic l.1 := fun z => ⟨z.val,ht z.val z.property⟩
  exact ⟨fun j hj => h.back he j (ht j hj),
    congrFun (h.same he.symm) ⟨_,Language.subst r.2.2.property k⟩⟩

end Demand

theorem holds_fin (U : Ultra B) (s : Finset R) (P : R → Set D)
    (hp : ∀ r ∈ s, U.holds (e.run (P r))) :
    U.holds (e.run {d | ∀ r ∈ s, d ∈ P r}) := by
  induction s using Finset.induction_on with
  | empty => simpa [e.total] using U.top
  | @insert r s _ ih =>
    simp only [Finset.forall_mem_insert] at *
    exact U.up (e.meet _ _) (U.meet hp.1 (ih hp.2))

end IU1645.History
end
#print axioms IU1645.History.available
#print axioms IU1645.History.Demand.copy
