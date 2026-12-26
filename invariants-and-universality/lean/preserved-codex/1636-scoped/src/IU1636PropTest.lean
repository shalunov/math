import IU1636Application
import UniFSigma1633

/-! The W-name test of §16.3.3 in the two-element Boolean algebra.
Its interpreted cylinders are open in the ordinary product topology.
The same named test yields both the Fσ decomposition and universality. -/

set_option autoImplicit false
noncomputable section
namespace IU.Model1636
open scoped Classical
open IU.Root IU.Root.Ch17.JointGroups
open InvariantsUniversality.KunenBorel

def propRows (z : Cantor × Cantor) : Fin 2 → IU1633.RealName Prop :=
  fun i n => Packing.twoRecord z.1 z.2 i n = true

def propTest (D : EastonBV.Name Prop) : Set (Cantor × Cantor) :=
  {z | IU1633.Names.test D (propRows z)}

theorem continuous_pair_bit (i : Fin 2) (n : ℕ) :
    Continuous (fun z : Cantor × Cantor => Packing.twoRecord z.1 z.2 i n) := by
  refine (continuous_apply n).comp ?_
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

/-- Each signed bit is the preimage of a subset of the discrete bit space.
A cylinder imposes finitely many of these conditions. -/
theorem prop_hit_open (c : IU1633.Cylinder (Fin 2)) :
    IsOpen {z | IU1633.hit c (propRows z)} := by
  simp only [IU1633.hit, iInf_Prop_eq, Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun a => ?_
  exact (isOpen_discrete {b : Bool | IU1633.lit (b = true) a.val.2.2}).preimage
    (continuous_pair_bit a.val.1 a.val.2.1)

theorem prop_open_value (w : IU1633.Cylinder (Fin 2) → Prop) :
    IsOpen {z | IU1633.openValue w (propRows z)} := by
  simp only [IU1633.openValue, iSup_Prop_eq, inf_Prop_eq, Set.ofPred_exists]
  refine isOpen_iUnion fun c => ?_
  by_cases hc : w c
  · simpa only [hc, true_and] using prop_hit_open c
  · simp [hc]

theorem prop_test_fsigma (D : EastonBV.Name Prop)
    (hF : IU1633.Names.NamedFSigma (Fin 2) D) : ClosedUnion (propTest D) := by
  obtain ⟨w, hw⟩ := (IU1633.Names.fsigma_iff (Fin 2) D).mpr hF
  refine ⟨fun m => {z | IU1633.openValue (w m) (propRows z)}ᶜ,
    fun m => (prop_open_value (w m)).isClosed_compl, ?_⟩
  ext z
  change IU1633.Names.test D (propRows z) ↔ _
  rw [hw, iSup_Prop_eq, Set.mem_iUnion]
  rfl

/-- The named independent labellings give separate Cantor labels by
deciding each proposition that codes a bit. -/
theorem prop_test_decoder (D : EastonBV.Name Prop)
    (hu : IU1633.Names.universalTruth (X := fun _ => Labels) axis D = ⊤) :
    Decoder Labels (propTest D) := by
  have h := (IU1633.Names.truth_iff (X := fun _ => Labels) axis D).mpr hu
  intro S
  obtain ⟨f,hf⟩ := h (fun x => (x 0,x 1) ∈ S)
  let l (i : Fin 2) (a : Labels) : Cantor := fun n => decide (f i a n)
  refine ⟨l 0,l 1,fun a b => ?_⟩
  let x := Packing.twoRecord a b
  have he : propRows (l 0 a,l 1 b) = (fun i => f i (axis i x)) := by
    funext i n
    fin_cases i <;> exact decide_eq_true_eq
  change IU1633.Names.test D (propRows (l 0 a,l 1 b)) ↔ _
  rw [he]
  exact iff_of_eq (hf x).symm

/-- Ordinary consequences under the displayed arithmetic and an actual
two-valued named test. No evaluation of a forcing algebra at a filter
is used in this implication. -/
theorem coexistence_of_named_test
    (hcont : Cardinal.continuum = lam) (hν : (2 : Cardinal.{0}) ^ nu = theta)
    (hΛ : (2 : Cardinal.{0}) ^ lam = theta) (L : IntervalLadderSystem lam nu)
    (D : EastonBV.Name Prop) (hF : IU1633.Names.NamedFSigma (Fin 2) D)
    (hu : IU1633.Names.universalTruth (X := fun _ => Labels) axis D = ⊤) :
    Coexistence :=
  coexistence_of_binary_test hcont hν hΛ L (prop_test_fsigma D hF) (prop_test_decoder D hu)

#print axioms continuous_pair_bit
#print axioms prop_hit_open
#print axioms prop_open_value
#print axioms prop_test_fsigma
#print axioms prop_test_decoder
#print axioms coexistence_of_named_test
end IU.Model1636
