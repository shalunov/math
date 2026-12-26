import IU1635Complete
import IU1772Receiver

/-! §17.7.2, uni:val:mixed, Prescribed local failures.

The Boolean-valued statement uses arbitrary W-names on the checked
ordinal rosters. All readings, including the simultaneous source
witnesses, are on the same full product. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000

noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name
open SparseSpectrum MixedSupport MixedSupport.Gate
open DeltaCount (Stage)
variable {κ : Cardinal.{u}}

/-- The factor, station chain and witnesses are those of the original
§16.3.5 continuation. Each coordinate can request a different lower set
of stages, up to and including the whole iteration. -/
def OriginalSources (A : GroundScale κ 0) (S : Set (Index κ))
    (gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    (d : ∀ i, Factor (A.ν i)) : Prop :=
  ∃ r : ∀ i : (Sᶜ : Set (Index κ)), Reference A gch d i.val,
    (∀ i, let o := IU1635.chosen (block_hyp (A.regular i.val) gch)
          (r i).g = o.order ∧ HEq (r i).F o.signed.real ∧ Captures (r i).F) ∧
    ∀ (I : ∀ i : (Sᶜ : Set (Index κ)), Set (Stage (succ (succ (A.ν i.val)))))
      (hI : ∀ i, IsLowerSet (I i)) (p : ProductOrder d),
      ∃ q ≤ p, (∀ i ∈ S, q i = p i) ∧
        ∀ i : (Sᶜ : Set (Index κ)),
          let π := (r i).project
          Witnesses (r i).F (read (r i).g (hI i) (π.read q)) ∧
            ∀ t ∈ upperBounds (I i), slice t (π.read q).val.2 = slice t (π.read p).val.2

/-- Prescribed local failures for the given scale and arbitrary ground S.
The hypotheses include no local block, station or support premise. -/
theorem uni_val_mixed
    (gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    (hκ : κ.IsSingular) (ν : Index κ → Cardinal.{u})
    (reg : ∀ i, (ν i).IsRegular) (below : ∀ i, ν i < κ)
    (cof : ∀ b < κ, ∃ i, b < ν i)
    (first : ∀ i, (∀ j, i ≤ j) → κ.ord.cof < ν i)
    (space : Spacing ν) (S : Set (Index κ)) :
    ∃ A : GroundScale κ 0, A.ν = ν ∧ ∃ d, OnSites A S gch d ∧
      PrintedDisplays A S d ∧ Details A S d ∧ GateConclusions A S gch d ∧
      Simultaneous A S gch d ∧ OriginalSources A S gch d := by
  classical
  have width (i : Index κ) : κ.ord.cof < ν i := by
    obtain ⟨j,_,hj⟩ := wellFounded_lt.has_min (univ : Set (Index κ)) ⟨i,trivial⟩
    have least (k : Index κ) : j ≤ k := le_of_not_gt (hj k (mem_univ k))
    rcases (least i).eq_or_lt with e|lt
    · exact (first j least).trans_eq (congrArg ν e)
    · exact (first j least).trans ((lt_succ _).trans
        ((lt_succ _).trans (spacing_all_lt wellFounded_lt space lt)))
  let A : GroundScale κ 0 :=
    ⟨ν,width,fun i => aleph0_pos.trans_le (reg i).aleph0_le,below,reg,cof,space⟩
  let h (i : Index κ) := block_hyp (A.regular i) gch
  have b (i : Index κ) := IU1635.uni_locked_block_complete _ _ _ (h i)
  -- Retain the chosen object before forgetting its identity by existential elimination.
  let o (i : Index κ) := IU1635.chosen (h i)
  have pos (i : Index κ) := (o i).positive (h i) (IU1635.clean_pair_lemma _ _ _ (h i))
  let d (i : Index κ) : Factor (A.ν i) :=
    if i ∈ S then prepFactor (h i) (b i).1
    else fullFactor (h i) (b i).1 (o i).order (pos i).2.1 (pos i).2.2.2.1
  have s : OnSites A S gch d := by
    intro i
    refine ⟨(b i).1,(b i).2.1,fun hi => ite_eq_left hi,fun hi => ?_⟩
    exact ⟨(o i).order,(pos i).2.1,(pos i).2.2.2.1,(pos i).1,(pos i).2.2.1,
      (pos i).2.2.2.2.1,(pos i).2.2.2.2.2.1,(pos i).2.2.2.2.2.2,ite_eq_right hi⟩
  let r (i : (Sᶜ : Set (Index κ))) : Reference A gch d i.val :=
    ⟨(b i.val).1,(o i.val).order,(pos i.val).2.1,(pos i.val).2.2.2.1,
      ite_eq_right i.property,(o i.val).signed.real⟩
  have cap (i : (Sᶜ : Set (Index κ))) : Captures (r i).F := (o i.val).original_captures
  obtain ⟨pr,det⟩ := compute_on_sites hκ s
  exact ⟨A,rfl,d,s,pr,det,s.gate_conclusions hκ,⟨⟨r⟩,simultaneous_sources hκ⟩,
    r,fun i => ⟨rfl,HEq.rfl,cap i⟩,simultaneous_sources hκ r cap⟩

end MixedBV
end
