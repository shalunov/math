import Comparisons1639

/-! §16.3.9. Public entry points for the independent calculations. The
locked forcing, the calculation over the intermediate universe and the
ordinary calculation use their own arithmetic. This module does not
assert an interpretation between successive universes. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open EastonBV EastonBV.Name
namespace IU1639.NamedGroup
universe u

/-- Only the printed positive continuation is used. The graph, both
powers and the guesses are in the very same completion. -/
theorem signed_preparation (gch : GCH.{u}) :
    IU1635.Preparation (ℵ_ 2 : Cardinal.{u}) (ℵ_ 4) ℵ₁ ∧
    ∃ g : IU1635.Gates (ℵ_ 4 : Cardinal.{u}) ℵ₁,
      g.Signed ∧ g.Size ∧ g.Closed ∧ g.CC ∧
      IU1635.Universal g.Full (Order.succ ℵ₁) g.host ∧
      IU1635.Powers g.Full (ℵ_ 2) (ℵ_ 4) ℵ₁ ∧
      IU1635.Guesses g.Full (ℵ_ 2) ℵ₁ (IU1635.ladderSet (ℵ_ 2) ℵ₁) := by
  obtain ⟨hp,_,g,hs,hz,hc,hd,hu,hpow,hguess⟩ := locked gch
  refine ⟨hp,g,hs,hz,hc,hd,hu,?_,?_⟩
  · rw [← succ_one]
    exact hpow
  · rw [← succ_one]
    exact hguess

variable {κ : Cardinal.{u}}

/-- Fix the variety first. At every sufficiently late stage each nonzero
piece has a refinement carrying a single ground host. This host receives
the ordinary section groups of all class-two graphs at that stage. -/
def ReceivesSections (i : Stage κ) (W : ℕ → AddStage i) : Prop :=
  ∀ p : AddStage i, ⊥ < p → ∃ q : AddStage i, ⊥ < q ∧ q ≤ p ∧
    ∃ (H : Type u) (_ : Group H) (s : H ↪ Slot κ),
      ClassTwo H ∧ checkedLaws q W s ∧ checkedLaws (addStageMap i q) (addStageMap i ∘ W) s ∧
      ∀ K : Fiber κ (AddStage i), ⊥ < K.p → K.p ≤ q →
        K.p ≤ modelTest W K.A → K.p ≤ modelTest (twoCode _) K.A →
        ∃ f : K.Point →* H, Function.Injective f

theorem bounded_sections (hk : ℵ₀ ≤ κ) (h : HypothesisA κ) (V : Name (AddFull κ)) :
    ∃ i : Stage κ, ∀ j ≥ i, ∃ W : ℕ → AddStage j,
      addStageMap j ∘ W = readLaws V ∧ ReceivesSections j W ∧
      ∀ (p : AddFull κ) (D M : Name (AddFull κ)),
        p ≤ groupTest (table κ D M) → p ≤ lawsAt κ V D M →
        p ≤ modelTest (twoCode _) (table κ D M) →
        ∃ k : Stage κ, j ≤ k ∧ ∀ l ≥ k, ∃ (r : ℕ → AddStage l) (K : Fiber κ (AddStage l)),
          addStageMap l ∘ r = readLaws V ∧ ReceivesSections l r ∧
          addStageMap l K.p = p ∧ push (addStageMap l) K.A = table κ D M ∧
          K.p ≤ modelTest r K.A ∧ K.p ≤ modelTest (twoCode _) K.A := by
  have hx : #(NatKey.{u}) ≤ κ := by simpa [NatKey] using hk
  obtain ⟨i,hi⟩ := stage_values (B := AddFull κ) (S := AddStage (κ := κ))
    hk (add_ccc (Order.succ κ)) (addStageMap (κ := κ)) (addStage_mono κ)
    (addStage_dense hk) hx (coeff NatKey.{u} V)
  refine ⟨i,fun j hj => ?_⟩
  obtain ⟨w,hw⟩ := hi j hj
  refine ⟨fun n => w ⟨n⟩,funext fun n => congrFun hw ⟨n⟩,stage_sections hk h j _,?_⟩
  intro p D M hg hm ht
  let A := table κ D M
  obtain ⟨k,hk'⟩ := eventual_graphs hk p (readLaws V) A A (diagonal A)
  refine ⟨max j k,le_max_left _ _,fun l hl => ?_⟩
  obtain ⟨q,r,a,b,f,hq,hr,ha,_,_,he,_,_,_⟩ := hk' l ((max_le_iff.mp hl).2)
  have HH := he.mpr (le_inf hg hm)
  have htwo : addStageMap l ∘ twoCode (AddStage l) = twoCode (AddFull κ) :=
    funext fun _ => map_bit _ _
  refine ⟨r,⟨a,q,HH.trans inf_le_left,slot_nonempty hk⟩,hr,stage_sections hk h l _,
    hq,ha,HH,?_⟩
  change q ≤ modelTest _ a
  rw [← stage_order q,map_model,hq,htwo,ha]
  exact ht

end IU1639.NamedGroup
