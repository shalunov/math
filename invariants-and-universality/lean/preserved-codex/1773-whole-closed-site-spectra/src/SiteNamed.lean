import SiteSuccessors
import MixedDisplays

/-! The owner's exact printed displays, without any recoding of the factors. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace ClosedSites
open Set Cardinal Ordinal Order Filter
open scoped Classical

open EastonGround SparseSpectrum MixedBV
variable {κ : Cardinal.{u}} {α : Ordinal.{u}} {A : GroundScale κ 0}
    {S : Set (Index κ)} {d : ∀ i, Factor (A.ν i)}

theorem selected_sup (A : GroundScale κ 0) (S : Set (Index κ)) (i : Iic κ.ord.cof.ord)
    (h : IsSuccLimit i.val) :
    sSup (((fun j => succ (A.ν j)) '' S) ∩ Iio (cutSize A.ν i.val)) = cutSize A.ν i.val ↔
      i ∈ accumulation S :=
  (sup_successors_iff A S _).trans (successors A S i.property h)

def namedSpectrum (ν : Index κ → Cardinal.{u}) {P : Type u} [Preorder P] (c : PosetRO P) :
    Set (Iic κ.ord.cof.ord) :=
  {i | 0 < i.val ∧ IsSuccLimit i.val ∧
    ∃ l : Levels (cutSize ν i.val), 1 < namedValNumber l c}

def NamedValues (A : GroundScale κ 0) (S : Set (Index κ)) (d : ∀ i, Factor (A.ν i)) : Prop :=
  ∀ i : Iic κ.ord.cof.ord, IsSuccLimit i.val →
    let r := cutSize A.ν i.val
    r.IsSingular ∧ ℵ_ r.ord ≠ r ∧ Nonempty (Levels r) ∧
    ∀ l : Levels r, ∀ c : PosetRO (ProductOrder d), c ≠ ⊥ →
      namedOrdNumber l c = 1 ∧ Bip.number l c = namedValNumber l c ∧
      namedValNumber l c = (if i ∈ accumulation S then succ r else 1) ∧
      Wood.number l c = 1

theorem named_values (hα : κ = ℵ_ α)
    (large : ∀ j, (∀ k, j ≤ k) → α.card < A.ν j) (p : PrintedDisplays A S d) :
    NamedValues A S d := by
  intro i hi
  obtain ⟨sing,_,nf⟩ := threshold hα large i.property hi
  refine ⟨sing,nf,levels_exist sing,?_⟩
  intro l c hc
  obtain ⟨o,b,v,w⟩ := (p.singular _ sing).2.2.2 l c hc
  refine ⟨o,b,?_,?_⟩
  · simpa only [nf,false_or,selected_sup A S i hi] using v
  · exact w.trans (ite_eq_right nf)

theorem named_exact (h : NamedValues A S d) {c : PosetRO (ProductOrder d)} (hc : c ≠ ⊥) :
    namedSpectrum A.ν c = accumulation S := by
  ext i
  constructor
  · rintro ⟨_,hi,l,gt⟩
    by_contra hx
    have eq := ((h i hi).2.2.2 l c hc).2.2.1
    rw [ite_eq_right hx] at eq
    exact gt.ne eq.symm
  · intro hx
    have hi : IsSuccLimit i.val := Reaches.limit hx
    obtain ⟨sing,_,⟨l⟩,nums⟩ := h i hi
    refine ⟨hi.pos,hi,l,?_⟩
    rw [(nums l c hc).2.2.1,ite_eq_left hx]
    exact (one_lt_aleph0.trans_le sing.aleph0_le).trans (lt_succ _)

theorem positive_top (p : PrintedDisplays A S d) : (⊤ : PosetRO (ProductOrder d)) ≠ ⊥ := by
  obtain ⟨x⟩ := p.inhabited
  exact fun e => roSet_bot x ((condition_le_iff _ _).mp (le_top.trans_eq e))

end ClosedSites
end
