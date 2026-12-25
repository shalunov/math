module
public import CycleApprox
public import CycleCRT
public import CycleIteration
public import FixedBorelCyclicGeneratorExact
public import MixedCyclicGuestFrameExact

@[expose] public section
namespace InvariantsUniversality.BorelCycles
open scoped Classical Cardinal DirectSum Coordinates LevelDivision.Code LevelDivision BorelTensors
open Function MeasureTheory Coordinates LevelDivision LevelDivision.Code BorelTensors KunenBorel
open SuccessiveRoots IU.Root.Ch17.JointGroups
noncomputable section
set_option synthInstance.maxSize 512

/-! §16.2.6, adic records. Label the lifts from the mixed prime bases.
The finite orders are prime powers, with tag none reserved for free lifts.
The prescribed generator tuple values land in the actual adic product. -/

namespace Dense

variable (A : Type) [AddCommGroup A]

theorem tag_exists (j : GuestIndex A) : ∃ t : MixedTag, mixedOrder t = guestOrder A j := by
  rcases (mixedPrimeBasis A j.1.val).shape j.2 with h | ⟨a,ha,h⟩
  · exact ⟨none,h.symm⟩
  · exact ⟨some (j.1,⟨a,ha⟩),h.symm⟩

def tag (j : GuestIndex A) : MixedTag := (tag_exists A j).choose

theorem tag_order (j : GuestIndex A) : mixedOrder (tag A j) = guestOrder A j :=
  (tag_exists A j).choose_spec

def labelLift (p : GuestIndex A ↪ Cantor) : CyclicSum (guestOrder A) →+ W :=
  cyclicAssemble (fun j => cyclicGenerator labelOrder (tag A j,p j)) (fun j => by
    rw [← tag_order]
    change labelOrder (tag A j,p j) • cyclicGenerator labelOrder (tag A j,p j) = 0
    rw [cyclicGenerator, ← map_nsmul, cyclicCoeff_killed, map_zero])

theorem labelLift_generator (p : GuestIndex A ↪ Cantor) (j : GuestIndex A) :
    labelLift A p (cyclicGenerator (guestOrder A) j) =
      cyclicGenerator labelOrder (tag A j,p j) :=
  cyclicAssemble_generator _ _ _

end Dense

/-- One fixed form on finite words. Each of its finite-stage evaluations is
Borel and it realizes the given form exactly on all guest words, simultaneously
for every sum and every tuple of lifts. -/
theorem dense_forms {K : Type} (hk : ℵ₀ ≤ #K) (hkc : #K ≤ Cardinal.continuum)
    (hK : Kunen K) (n : ℕ) :
    ∃ f : Form n W Adic,
      (∀ k : ℕ, Measurable (fun x : Fin (n+1) → Adic => f (fun i => approx k (x i)))) ∧
      ∀ (A : Fin (n+1) → Type) [∀ i, AddCommGroup (A i)], (∀ i, #(A i) ≤ #K) →
      ∀ g : MultilinearMap ℤ A Adic,
      ∃ e : ∀ i, CyclicSum (guestOrder (A i)) →+ W,
        ∀ z : ∀ i, CyclicSum (guestOrder (A i)),
          f (fun i => e i (z i)) = g (fun i => guestSource (A i) (z i)) := by
  let _ := baddAdic.std
  obtain ⟨f,hf,prescribe⟩ := fixed_borel_cyclic_generator_receiver hk hkc hK n
    (fun _ => MixedTag) (fun _ => mixedOrder) (fun _ => mixedTag_measurable)
    baddAdic.add (zsmul_measurable_of_add_neg baddAdic.add baddAdic.neg)
  refine ⟨f,fun k => hf.comp (Measurable.of_eval fun i =>
    (approxRaw_measurable k).comp (measurable_pi_apply i)),?_⟩
  intro A _ hA g
  let X (i : Fin (n+1)) := GuestIndex (A i)
  let o (i : Fin (n+1)) := guestOrder (A i)
  let G := g.compLinearMap (M₁ := MultiCyclicAxes o)
    (fun i => (guestSource (A i)).toIntLinearMap)
  let t (z : ∀ i, X i) := G (multicyclicGenerator o z)
  have killed (z : ∀ i, X i) (i : Fin (n+1)) :
      mixedOrder (Dense.tag (A i) (z i)) • t z = 0 := by
    rw [Dense.tag_order, ← natCast_zsmul]
    let v := multicyclicGenerator o z
    have hv : (o i (z i) : ℤ) • v i = 0 := multicyclicGenerator_annihilated o z i
    have eq : G.toLinearMap v i (v i) = t z := by
      rw [MultilinearMap.toLinearMap_apply, update_eq_self]
    rw [← eq, ← map_smul, hv, map_zero]
  obtain ⟨p,hp⟩ := prescribe X (fun i => guestSmall (A i) hk (hA i)) t
    (fun i => Dense.tag (A i)) killed
  let e (i : Fin (n+1)) := Dense.labelLift (A i) (p i)
  have hcomp : f.compLinearMap (M₁ := MultiCyclicAxes o)
      (fun i => (e i).toIntLinearMap) = G := by
    apply finite_multicyclic_ext (n+1) X o
    intro z
    change f (fun i => Dense.labelLift (A i) (p i) (cyclicGenerator (guestOrder (A i)) (z i))) =
      t z
    simp_rw [Dense.labelLift_generator]
    exact hp z
  exact ⟨e,fun z => DFunLike.congr_fun hcomp z⟩

#print axioms Dense.tag_exists
#print axioms Dense.tag_order
#print axioms Dense.labelLift_generator
#print axioms dense_forms

end
end InvariantsUniversality.BorelCycles
