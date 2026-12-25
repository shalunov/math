module
public import CycleIteration

@[expose] public section
namespace InvariantsUniversality.BorelCycles
noncomputable section

/-! §16.2.6, iteration. Change factors by a measurable projection
with an algebraic section, then combine factors on disjoint blocks. -/

namespace FixedForm
variable {K X Y Z : Type} {n : ℕ} [AddCommGroup X] [MeasurableSpace X]
  [AddCommGroup Y] [MeasurableSpace Y] [AddCommGroup Z] [MeasurableSpace Z]

theorem input (h : FixedForm K n X Y) (p : Z →ₗ[ℤ] X)
    (mp : Measurable p) (s : X →ₗ[ℤ] Z) (inv : ∀ x, p (s x) = x) :
    FixedForm K n Z Y := by
  obtain ⟨F,mF,hF⟩ := h
  refine ⟨F.compLinearMap (M₁ := fun _ => Z) (fun _ => p),
    mF.comp (Measurable.of_eval fun i => mp.comp (measurable_pi_apply i)), ?_⟩
  intro A _ hA f
  obtain ⟨e,he⟩ := hF A hA f
  exact ⟨fun i => s.comp (e i), fun x =>
    (congrArg F (funext fun i => inv (e i (x i)))).trans (he x)⟩

theorem output (h : FixedForm K n X Y) (p : Y →ₗ[ℤ] Z)
    (mp : Measurable p) (s : Z →ₗ[ℤ] Y) (inv : ∀ z, p (s z) = z) :
    FixedForm K n X Z := by
  obtain ⟨F,mF,hF⟩ := h
  refine ⟨p.compMultilinearMap F, mp.comp mF, ?_⟩
  intro A _ hA f
  obtain ⟨e,he⟩ := hF A hA (s.compMultilinearMap f)
  exact ⟨e, fun x => (congrArg p (he x)).trans (inv (f x))⟩

theorem pair (h : FixedForm K n (ℕ → X) Y) (g : FixedForm K n (ℕ → X) Z) :
    FixedForm K n (ℕ → X) (Y × Z) := by
  obtain ⟨F,mF,hF⟩ := h
  obtain ⟨G,mG,hG⟩ := g
  let c := Equiv.natSumNatEquivNat
  let read (a : ℕ → ℕ ⊕ ℕ) : (ℕ → X) →ₗ[ℤ] (ℕ → X) :=
    LinearMap.pi fun k => LinearMap.proj (φ := fun _ : ℕ => X) (c (a k))
  have mr (a : ℕ → ℕ ⊕ ℕ) : Measurable (read a) :=
    Measurable.of_eval fun k => measurable_pi_apply (c (a k))
  let left := read Sum.inl
  let right := read Sum.inr
  let H : Form n (ℕ → X) (Y × Z) :=
    (F.compLinearMap (fun _ => left)).prod (G.compLinearMap (fun _ => right))
  refine ⟨H, (mF.comp (Measurable.of_eval fun i => (mr Sum.inl).comp (measurable_pi_apply i))).prodMk
    (mG.comp (Measurable.of_eval fun i => (mr Sum.inr).comp (measurable_pi_apply i))), ?_⟩
  intro A _ hA f
  obtain ⟨u,hu⟩ := hF A hA ((LinearMap.fst ℤ Y Z).compMultilinearMap f)
  obtain ⟨v,hv⟩ := hG A hA ((LinearMap.snd ℤ Y Z).compMultilinearMap f)
  let atK (k : ℕ) := LinearMap.proj (R := ℤ) (φ := fun _ : ℕ => X) k
  let slot (i : Fin (n+1)) : ℕ ⊕ ℕ → A i →ₗ[ℤ] X :=
    Sum.elim (fun k => (atK k).comp (u i)) (fun k => (atK k).comp (v i))
  let e (i : Fin (n+1)) : A i →ₗ[ℤ] (ℕ → X) := LinearMap.pi fun k => slot i (c.symm k)
  refine ⟨e,fun x => ?_⟩
  have readL (i : Fin (n+1)) : left (e i (x i)) = u i (x i) := by
    funext k
    change slot i (c.symm (c (Sum.inl k))) (x i) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have readR (i : Fin (n+1)) : right (e i (x i)) = v i (x i) := by
    funext k
    change slot i (c.symm (c (Sum.inr k))) (x i) = _
    rw [Equiv.symm_apply_apply]
    rfl
  exact Prod.ext ((congrArg F (funext readL)).trans (hu x))
    ((congrArg G (funext readR)).trans (hv x))

#print axioms input
#print axioms output
#print axioms pair
end FixedForm
end
end InvariantsUniversality.BorelCycles
