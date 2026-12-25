import IUGregoryDeltaSetPairReindex
import IUGregoryOriginalPhysicalLabels

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment

/-- Externally enumerate exactly the well-founded part on Nat. Its
actual set-theoretic numeral n is *not* assumed to have address n. -/
structure NormalizedActualWFPart (E : ℕ→ℕ→Bool) (nums : ℕ→ℕ) (omega : ℕ) where
  standard : OmegaStandard E nums omega
  address : ℕ≃WFPart (rawMem E)

namespace NormalizedActualWFPart

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
  (M : NormalizedActualWFPart E nums omega)

noncomputable def bits (a b : ℕ) : Bool :=
  decide (rawMem E (M.address a).val (M.address b).val)

def nfNums (n : ℕ) : ℕ := M.address.symm ⟨nums n,M.standard.nat_accessible n⟩

def nfOmega : ℕ := M.address.symm ⟨omega,M.standard.omega_accessible⟩

theorem bits_read (a b : ℕ) :
    rawMem M.bits a b ↔ rawMem E (M.address a).val (M.address b).val := by
  change decide (rawMem E (M.address a).val (M.address b).val)=true ↔ _
  exact decide_eq_true_iff

theorem numeral_address (n : ℕ) : (M.address (M.nfNums n)).val=nums n := by
  simp [nfNums]

theorem omega_address : (M.address M.nfOmega).val=omega := by
  simp [nfOmega]

theorem exists_of_standard (H : OmegaStandard E nums omega) :
    Nonempty (NormalizedActualWFPart E nums omega) := by
  let j : ℕ→WFPart (rawMem E) := fun n=>⟨nums n,H.nat_accessible n⟩
  let : Infinite (WFPart (rawMem E)) := Infinite.of_injective j
    (fun a b h=>H.nat_injective (congrArg Subtype.val h))
  obtain ⟨e⟩ : Nonempty (ℕ≃WFPart (rawMem E)) := nonempty_equiv_of_countable
  exact ⟨⟨H,e⟩⟩

theorem well_founded : WellFounded (rawMem M.bits) := by
  have acc (b : ℕ) (h : Acc (rawMem E) (M.address b).val) : Acc (rawMem M.bits) b := by
    have lift (x : ℕ) (hx : Acc (rawMem E) x) :
        ∀ y,(M.address y).val=x → Acc (rawMem M.bits) y := by
      induction hx with
      | intro x _ ih =>
        intro y e
        refine .intro y (fun z hz=>?_ )
        have h' : rawMem E (M.address z).val x := e ▸ (M.bits_read z y).mp hz
        exact ih _ h' z rfl
    exact lift _ h b rfl
  exact ⟨fun b=>acc b (M.address b).property⟩

theorem standard_normalized : OmegaStandard M.bits M.nfNums M.nfOmega := by
  refine ⟨?_,?_,?_⟩
  · intro a
    by_cases h : M.bits a (M.nfNums 0)=false
    · exact h
    · have ht : rawMem M.bits a (M.nfNums 0) := by
        unfold rawMem
        cases e : M.bits a (M.nfNums 0)
        · exact (h e).elim
        · rfl
      have raw := (M.bits_read _ _).mp ht
      rw [M.numeral_address] at raw
      exact (Bool.false_ne_true ((M.standard.1 _).symm.trans raw)).elim
  · intro n a
    change rawMem M.bits a (M.nfNums (n+1)) ↔ rawMem M.bits a (M.nfNums n) ∨ a=M.nfNums n
    rw [M.bits_read,M.bits_read,M.numeral_address,M.numeral_address]
    have eq : (M.address a).val=nums n ↔ a=M.nfNums n := by
      exact ⟨fun h=>M.address.injective (Subtype.ext (h.trans (M.numeral_address n).symm)),
        fun h=>h.symm ▸ M.numeral_address n⟩
    exact (M.standard.2.1 n _).trans (or_congr Iff.rfl eq)
  · intro a
    change rawMem M.bits a M.nfOmega ↔ _
    rw [M.bits_read,M.omega_address]
    refine (M.standard.2.2 _).trans ?_
    exact exists_congr (fun n=>⟨fun h=>M.address.injective (Subtype.ext (h.trans (M.numeral_address n).symm)),
      fun h=>h.symm ▸ M.numeral_address n⟩)

theorem extensional
    (extR : ∀ a b,(∀ i,rawMem E i a ↔ rawMem E i b)→a=b) :
    ∀ a b,(∀ i,rawMem M.bits i a ↔ rawMem M.bits i b)→a=b := by
  intro a b h
  apply M.address.injective
  apply wfPart_extensional extR
  intro z
  obtain ⟨i,rfl⟩ := M.address.surjective z
  exact (M.bits_read i a).symm.trans ((h i).trans (M.bits_read i b))

theorem pair (pair : ∀ x y,∃ p,ModelsSetPair (rawMem E) p x y) :
    ∀ x y,∃ p,ModelsSetPair (rawMem M.bits) p x y := by
  intro x y
  obtain ⟨p,hp⟩ := wfPart_has_internal_pair pair (M.address x) (M.address y)
  obtain ⟨n,rfl⟩ := M.address.surjective p
  have h (i j : WFPart (rawMem E)) : wfRel (rawMem E) i j ↔
      rawMem M.bits (M.address.symm i) (M.address.symm j) := by
    simpa only [wfRel,M.address.apply_symm_apply] using (M.bits_read (M.address.symm i) (M.address.symm j)).symm
  exact ⟨n,by simpa using membership_equiv_transports_pair M.address.symm h hp⟩

theorem union (union : HasInternalUnion (rawMem E)) : HasInternalUnion (rawMem M.bits) := by
  intro a
  obtain ⟨z,hz⟩ := wfPart_has_internal_union union (M.address a)
  obtain ⟨n,rfl⟩ := M.address.surjective z
  refine ⟨n,fun x=>?_⟩
  refine (M.bits_read x n).trans ((hz (M.address x)).trans ?_)
  constructor
  · rintro ⟨y,hy,hx⟩
    obtain ⟨j,rfl⟩ := M.address.surjective y
    exact ⟨j,(M.bits_read j a).mpr hy,(M.bits_read x j).mpr hx⟩
  · rintro ⟨j,hj,hx⟩
    exact ⟨M.address j,(M.bits_read j a).mp hj,(M.bits_read x j).mp hx⟩

theorem sep (sep : SeparatesBoundedPredicates (rawMem E)) : SeparatesBoundedPredicates (rawMem M.bits) :=
  membership_equiv_transports_separation M.address.symm
    (fun a b=>by simpa only [wfRel,M.address.apply_symm_apply] using
      (M.bits_read (M.address.symm a) (M.address.symm b)).symm)
    (wfPart_separates_bounded sep)

theorem collect {A : Type} [LinearOrder A] (rk : ℕ→A)
    (up : ∀ x y,rawMem E x y → rk x<rk y)
    (cofinal : ∀ y a,a<rk y→∃ x,rawMem E x y ∧ a≤rk x)
    (h : RawCollectsBoundedRankMin rk (rawMem E)) :
    CollectsBoundedOverTuple (rawMem M.bits) :=
  membership_equiv_transports_collection M.address.symm
    (fun a b=>by simpa only [wfRel,M.address.apply_symm_apply] using
      (M.bits_read (M.address.symm a) (M.address.symm b)).symm)
    (wfPart_collects_bounded rk up cofinal h)

end NormalizedActualWFPart
end InvariantsUniversality.GregoryFragment
