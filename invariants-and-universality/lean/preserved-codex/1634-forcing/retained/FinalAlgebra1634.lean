import RealComparison1634

/-! Work directly on a possibly non-ccc composite Boolean algebra.
All comparisons use full names for the power sets. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.FaceRead
open Cardinal Order EastonBV EastonBV.Name IU1631 IU1632 IU1634.Borel IU.Model1636
open IU1633.Names
variable {B : Type} [CompleteBooleanAlgebra B]

theorem real_bits_eq (e : ULift.{0} ℕ ≃ C (ℵ₀ : Cardinal.{0}))
    (f g : C (ℵ₀ : Cardinal.{0}) → B) :
    beq (real (fun n => f (e ⟨n⟩))) (real (fun n => g (e ⟨n⟩))) =
      beq (bitsName f) (bitsName g) := by
  rw [← eqBits e]
  exact le_antisymm (le_iInf fun n =>
    let eq := real_eq.mp (le_refl (beq (real (fun n => f (e ⟨n⟩)))
      (real (fun n => g (e ⟨n⟩))))) n
    le_inf (le_himp_iff.mpr (eq.le.trans inf_le_right))
      (le_himp_iff.mpr (eq.ge.trans inf_le_right)))
    (real_eq.mpr (fun n => local_same (iInf_le _ n)))

/-- The full W-name bound on the set of reals yields a local covering
list by normalization. There is no bound on the external number of names. -/
theorem power_of_continuum [Nontrivial B] {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ)
    (h : NamedContinuum B κ) : Power B ℵ₀ κ := by
  obtain ⟨hc,R,hR,hs,ho⟩ := h
  obtain ⟨r,hr⟩ := lower_of_onto hR ho
  obtain ⟨u,hu,ht⟩ := Raw.enumerate bot_lt_top hs.ge
  obtain ⟨e⟩ := natAxis.{0}
  let pack (x : RealName B) : C (ℵ₀ : Cardinal.{0}) → B := fun i => x (e.symm i).down
  have he (x : RealName B) : (fun n => pack x (e ⟨n⟩)) = x := by
    funext n
    simp only [pack,e.symm_apply_apply]
  refine powerFromList hκ hc (fun i => pack (r i)) ?_ (fun j => pack (stream (u j))) ?_
  · intro i j hij
    rw [← real_bits_eq e,he,he]
    exact hr i j hij _ (real_eq.mp le_rfl)
  · intro v
    let t (n : ℕ) := v (e ⟨n⟩)
    have hv := ht (real t)
    rw [top_inf_eq,hR,show sub (real t) (check (roster NatKey)) = ⊤ from
      subset_typed (fun k : NatKey.{0} => t k.down)] at hv
    refine top_unique (hv.trans (iSup_mono fun j => ?_))
    rw [← real_bits_eq e,he]
    exact (le_inf le_rfl (le_top.trans (normalize_real ((hu j).trans_eq (hR _))))).trans
      (beq_trans _ _ _)

/-- The low-level outputs to consume in the final universe. In
particular, no real-valued decoder, named bit family, guessing or
smallness of the entire composite order occurs in this interface. -/
def BinaryData (W : Name B) : Prop :=
  NamedContinuum B lam ∧ FinalPower B nu theta ∧
  (cardinalCollapseTruth theta : B) = ⊥ ∧
  sub W (space B (Fin 2)) = ⊤ ∧ NamedFSigma (Fin 2) W ∧
  universalTruth (X := fun _ => Labels) axis W = ⊤

theorem of_realized {W : Name B} (h : Realized W) : BinaryData W := by
  obtain ⟨_,_,hc,hn,hν,_,hw,hfs,hu,_⟩ := h
  exact ⟨hc,hν,hn theta (uncountable_lam.trans lam_lt_theta),hw,hfs,hu⟩

def Display (B : Type) [CompleteBooleanAlgebra B] : Prop :=
  Power B ℵ₀ (ℵ_ 2) ∧ Power B (ℵ_ 1) (ℵ_ 3)

def Positive (W : Name B) : Prop :=
  Display B ∧
  namedBits (realizedDecoder W) ∧ strongSquare (realizedDecoder W) ∧
  realUniversal (realizedDecoder W) = ⊤ ∧ universal lam (realizedDecoder W) = ⊤ ∧
  someFSigma B = ⊤ ∧ allBorel B = ⊤ ∧
  faceBits (alternate (realizedDecoder W)) ∧ universal4 (alternate (realizedDecoder W))

theorem positive [Nontrivial B] {W : Name B} (h : BinaryData W) : Positive W := by
  obtain ⟨hc,hν,hn,_,hfs,hu⟩ := h
  have hp := power_of_continuum uncountable_lam.le hc
  obtain ⟨hbits,hs⟩ := square_from_binary hp hfs hu
  have hr := square_truth hs
  have hf := fsigma_top hbits hr
  exact ⟨⟨hp,finalPower (aleph0_le_aleph 3) hν hn⟩,hbits,hs,hr,
    (allRealsAlephTwo hp _).trans hr,hf,top_unique (hf.ge.trans (sigma_borel B)),
    alternate_bits hbits,alternate_universal hs⟩

end IU1634.FaceRead
