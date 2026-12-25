module
public import CycleDense
public import CycleAdicExtension
public import CycleRealize

@[expose] public section
namespace InvariantsUniversality.BorelCycles
open scoped Classical Cardinal Coordinates LevelDivision.Code LevelDivision SuccessiveRoots BorelTensors
open Function Set MeasureTheory Coordinates SuccessiveRoots LevelDivision LevelDivision.Code BorelTensors
noncomputable section
set_option synthInstance.maxSize 512

open KunenBorel

/-! §16.2.6, adic readback. For each axis use the same finite word
twice, once on the chosen lifts and once on their labels. -/

theorem labelled_input (A : Type) [AddCommGroup A]
    (e : CyclicSum (guestOrder A) →+ W) :
    ∃ a : A →ₗ[ℤ] Adic, ∀ x (k : ℕ), ∃ w : CyclicSum (guestOrder A),
      (∃ d, approx k (a x) - e w = k.factorial • d) ∧
      ∃ d, guestSource A w - x = k.factorial • d := by
  obtain ⟨i,hi⟩ := guestCRT A
  obtain ⟨u,hu⟩ := realizeCompletion
  refine ⟨(u.comp ((completionMap e).comp i)).toIntLinearMap, fun x k => ?_⟩
  obtain ⟨w,hw⟩ := quotientMod_surjective _ k.factorial ((i x).val k)
  have he := hu (completionMap e (i x)) k
  change _ = quotientOfHom k.factorial e ((i x).val k) at he
  have hs := hi x k
  rw [← hw, quotientOfHom_quotient] at he hs
  obtain ⟨d,hd⟩ := quotientMod_eq_iff.mp he
  obtain ⟨v,hv⟩ := quotientMod_eq_iff.mp hs
  exact ⟨w,⟨d,hd.symm⟩,v,hv.symm⟩

theorem adic_matches {n : ℕ} {A : Fin (n+1) → Type} [∀ i, AddCommGroup (A i)]
    (f : Form n W Adic) (b : Form n Adic Adic)
    (hb : ∀ x k, stage k (b x) = stage k (f (fun i => approx k (x i))))
    (g : MultilinearMap ℤ A Adic)
    (e : ∀ i, CyclicSum (guestOrder (A i)) →+ W)
    (he : ∀ z : ∀ i, CyclicSum (guestOrder (A i)),
      f (fun i => e i (z i)) = g (fun i => guestSource (A i) (z i))) :
    ∃ a : ∀ i, A i →ₗ[ℤ] Adic, ∀ x, b (fun i => a i (x i)) = g x := by
  choose a ha using fun i => labelled_input (A i) (e i)
  refine ⟨a,fun x => stage_ext fun k => ?_⟩
  choose w hw hs using fun i => ha i (x i) k
  rw [hb, AdicExtension.stage_congr f k (y := fun i => e i (w i)) hw, he]
  exact killed_linear_form_congr ((stage k).toIntLinearMap.compMultilinearMap g)
    k.factorial (fun z => stage_killed k (g z)) hs

/-- The same Borel form on C works on all mixed abelian guests. -/
theorem fixed_adic {K : Type} (hk : ℵ₀ ≤ #K) (hkc : #K ≤ Cardinal.continuum)
    (hK : Kunen K) (n : ℕ) : FixedForm K n Adic Adic := by
  obtain ⟨f,hm,hf⟩ := dense_forms hk hkc hK n
  obtain ⟨b,mb,hb⟩ := adic_extension f hm
  refine ⟨b,mb,?_⟩
  intro A _ hA g
  obtain ⟨e,he⟩ := hf A hA g
  exact adic_matches f b hb g e he

#print axioms labelled_input
#print axioms adic_matches
#print axioms fixed_adic
end
end InvariantsUniversality.BorelCycles
