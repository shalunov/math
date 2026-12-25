module
public import CycleApprox
public import CycleIteration
public import SingleAnchorCompletionExact

@[expose] public section
namespace InvariantsUniversality.BorelCycles
open scoped Classical Coordinates LevelDivision.Code LevelDivision BorelTensors
open Function MeasureTheory Coordinates LevelDivision LevelDivision.Code BorelTensors
noncomputable section
set_option synthInstance.maxSize 512

/-! §16.2.6, adic records. At stage k we need the value of the form
only modulo k! on both components. Finer representatives give the same
reduction, so these values form an element of the inverse limit. -/

abbrev Stage (k : ℕ) := Modulo (B CantorLex) k.factorial × Residues CantorLex k.factorial

def stage (k : ℕ) : Adic →+ Stage k where
  toFun x := (x.1.val k, x.2.val k)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem stage_killed (k : ℕ) (a : Adic) : k.factorial • stage k a = 0 := by
  refine Prod.ext (quotientMod_killed _ _) ?_
  change k.factorial • a.2.val k = 0
  ext i
  rw [Finsupp.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Finsupp.zero_apply]

theorem stage_ext {x y : Adic} (h : ∀ k, stage k x = stage k y) : x = y :=
  Prod.ext (Subtype.ext (funext fun k => congrArg Prod.fst (h k)))
    (Subtype.ext (funext fun k => congrArg Prod.snd (h k)))

namespace AdicExtension

def assembleStages (v : ℕ → Adic) (h : ∀ k l, k ≤ l → stage k (v l) = stage k (v k)) :
    Adic :=
  (⟨fun k => (v k).1.val k, fun k l hkl =>
    ((v l).1.property k l hkl).trans (congrArg Prod.fst (h k l hkl))⟩,
   ⟨fun k => (v k).2.val k, fun k l hkl =>
    ((v l).2.property k l hkl).trans (congrArg Prod.snd (h k l hkl))⟩)

theorem assembleStages_measurable {X : Type} [MeasurableSpace X] (v : ℕ → X → Adic)
    (h : ∀ x k l, k ≤ l → stage k (v l x) = stage k (v k x)) (hv : ∀ k, Measurable (v k)) :
    Measurable (fun x => assembleStages (fun k => v k x) (h x)) := by
  have mB : Measurable (fun x => (assembleStages (fun k => v k x) (h x)).1) := by
    apply (completionMeasurable_iff_digits BOrder _).mpr
    intro k
    exact (completionMeasurable_iff_digits BOrder (fun x => (v k x).1)).mp (hv k).fst k
  have mR : Measurable (fun x => (assembleStages (fun k => v k x) (h x)).2) :=
    (Measurable.of_eval fun k => (measurable_pi_apply k).comp (hv k).snd.subtype_coe).subtype_mk
  exact mB.prodMk mR

variable {n : ℕ}

/-- Congruence in every input suffices for equality at the given stage. -/
theorem stage_congr {M : Type} [AddCommGroup M] (f : Form n M Adic) (k : ℕ)
    {x y : Fin (n+1) → M} (h : ∀ i, ∃ d : M, x i - y i = k.factorial • d) :
    stage k (f x) = stage k (f y) :=
  killed_linear_form_congr ((stage k).toIntLinearMap.compMultilinearMap f) k.factorial
    (fun z => stage_killed k (f z)) h

theorem stage_add (f : Form n W Adic) (k : ℕ) (x : Fin (n+1) → Adic)
    (i : Fin (n+1)) (a b : Adic) :
    stage k (f (fun j => approx k (update x i (a+b) j))) =
      stage k (f (fun j => approx k (update x i a j))) +
      stage k (f (fun j => approx k (update x i b j))) := by
  let u (j : Fin (n+1)) := approx k (x j)
  have eval (z : Adic) : (fun j => approx k (update x i z j)) = update u i (approx k z) := by
    funext j
    by_cases h : j = i
    · subst j
      simp only [update_self]
    · simp only [update_of_ne h, u]
  rw [eval, eval, eval, ← map_add, ← f.map_update_add]
  apply stage_congr
  intro j
  by_cases h : j = i
  · subst j
    simp only [update_self]
    exact approx_add a b k
  · exact ⟨0, by simp only [update_of_ne h, sub_self, nsmul_zero]⟩

end AdicExtension

open AdicExtension

/-- Extend the generator form by its finite evaluations at each factorial.
Measurability uses the evaluation maps only, with no Borel hypothesis on
the guest or on the assignment of its labels. -/
theorem adic_extension {n : ℕ} (f : Form n W Adic)
    (hm : ∀ k : ℕ, Measurable (fun x : Fin (n+1) → Adic => f (fun i => approx k (x i)))) :
    ∃ b : Form n Adic Adic, Measurable b ∧
      ∀ x k, stage k (b x) = stage k (f (fun i => approx k (x i))) := by
  let v (k : ℕ) (x : Fin (n+1) → Adic) := f (fun i => approx k (x i))
  have h (x : Fin (n+1) → Adic) (k l : ℕ) (hkl : k ≤ l) :
      stage k (v l x) = stage k (v k x) :=
    stage_congr f k (fun i => approx_refines (x i) hkl)
  let g (x : Fin (n+1) → Adic) := assembleStages (fun k => v k x) (h x)
  have add (x : Fin (n+1) → Adic) (i : Fin (n+1)) (a b : Adic) :
      g (update x i (a+b)) = g (update x i a) + g (update x i b) := by
    apply stage_ext
    intro k
    rw [map_add]
    exact stage_add f k x i a b
  let b : Form n Adic Adic := MultilinearMap.mk' g add (fun x i c a =>
    let u : Adic →+ Adic := AddMonoidHom.mk' (fun z => g (update x i z)) (add x i)
    map_zsmul u c a)
  exact ⟨b, assembleStages_measurable v h hm, fun _ _ => rfl⟩

#print axioms stage_killed
#print axioms stage_ext
#print axioms adic_extension
end
end InvariantsUniversality.BorelCycles
