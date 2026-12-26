import MBV.BpMiss

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {ρ k : Cardinal.{u}} {P : Type u} [Preorder P]
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "N" => Name B
namespace Bip
variable {l : Levels ρ} {d : PosetRO P}

/-- Nonemptiness of the actual test class even in the one-host case. -/
theorem exists_guest (hr : ρ.IsSingular) (l : Levels ρ) :
    ∃ X : N, Guest l X ⊤ := by
  classical
  obtain ⟨v⟩ : Nonempty V := mk_ne_zero_iff.mp ((mk_ord_toType _).trans_ne hr.pos.ne')
  let a : DegreeChoices P ρ := {
    pick := fun _ y => if y = v then ⊤ else ⊥
    all := fun _ => top_unique (le_iSup_of_le v (by simp))
    unique := by
      intro i x y ne
      by_cases h : x = v
      · subst x
        simp [ne.symm]
      simp [h] }
  obtain ⟨X,hX,test,_⟩ := bip_star hr l (fun _ => ρ.ord.cof) (fun _ => le_rfl)
    (fun _ => hr.cof_ord_lt) a
  exact ⟨_,guest_read hX test⟩

theorem Cover.nonempty {J : Type u} (h : Cover l J d) (hr : ρ.IsSingular) (hd : d ≠ ⊥) :
    1 ≤ #J := by
  obtain ⟨_,_,cov⟩ := h
  have pos : ∃ p : P, condition p ≤ d := by
    by_contra hn
    exact hd (bot_unique (fun p hp => (hn ⟨p,(condition_le_iff _ _).mpr hp⟩).elim))
  obtain ⟨p,hp⟩ := pos
  obtain ⟨X,hX⟩ := exists_guest (P := P) hr l
  obtain ⟨_,_,j,_⟩ := cov ⊤ X hX p hp le_top
  exact Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨j⟩)

theorem Cover.large {J : Type u} (h : Cover l J d) (hd : d ≠ ⊥) (m : Miss P l) :
    succ ρ ≤ #J := by
  obtain ⟨Y,hY,cov⟩ := h
  apply le_of_not_gt
  intro small
  obtain ⟨X,hX,miss⟩ := m J (Order.lt_succ_iff.mp small) Y
  have pos : ∃ p : P, condition p ≤ d := by
    by_contra hn
    exact hd (bot_unique (fun p hp => (hn ⟨p,(condition_le_iff _ _).mpr hp⟩).elim))
  obtain ⟨p,hp⟩ := pos
  obtain ⟨q,hq,j,E,hE⟩ := cov ⊤ X hX p hp le_top
  have hq' := (condition_mono hq).trans hp
  have graph : GraphAt (ordLabel ρ.ord) (condition q) (Y j) := by
    refine ⟨hq'.trans (hY j).dom,fun x y => Plain.subcontext hq' ((hY j).symm x y),?_⟩
    intro x
    exact bot_unique ((inf_le_inf hq' le_rfl).trans_eq ((hY j).loopless x))
  exact miss j q graph E hE

/-- Equality with the original named number on the very same piece.
The upper direction reuses its actual covers. -/
theorem same_number (hr : ρ.IsSingular) (hd : d ≠ ⊥)
    (someCover : ∃ J : Type u, NamedValCover l J d)
    (cases : namedValNumber l d = 1 ∨ (namedValNumber l d = succ ρ ∧ Miss P l)) :
    number l d = namedValNumber l d := by
  let A := {k | ∃ M : Type u, #M = k ∧ NamedValCover l M d}
  let C := {k | ∃ M : Type u, #M = k ∧ Cover l M d}
  obtain ⟨J,hJ⟩ := someCover
  have a : #J ∈ A := ⟨J,rfl,hJ⟩
  have c : #J ∈ C := ⟨J,rfl,restrict_guests hJ⟩
  refine (le_csInf ⟨_,a⟩ ?_).antisymm (le_csInf ⟨_,c⟩ ?_)
  · rintro _ ⟨M,rfl,cov⟩
    exact csInf_le' (show #M ∈ C from ⟨M,rfl,restrict_guests cov⟩)
  rintro _ ⟨M,rfl,cov⟩
  rcases cases with one|⟨eq,miss⟩
  · exact one.trans_le (cov.nonempty hr hd)
  exact eq.trans_le (cov.large hd miss)

#print axioms exists_guest
#print axioms Cover.nonempty
#print axioms Cover.large
#print axioms same_number
end Bip
end MixedBV
end
