import AnswerDefs

universe u

namespace InvariantsUniversality.FixedMoving
open Cardinal InvariantsUniversality.MissingColors
open InvariantsUniversality.Boundary.RegressiveOperations

/-- Two copies of the printed real guests with the same generator in a host
encode the same real. The images of the whole diagonal orbit agree. -/
private theorem generator_determines_real {K : Type u} {F : K → K → K}
    {η ξ : ℕ → Bool} {a b : ℕ ↪ K}
    (ha : ∀ i j, F (a i) (a j) = a (realGuest η i j))
    (hb : ∀ i j, F (b i) (b j) = b (realGuest ξ i j))
    (h : a 0 = b 0) : η = ξ := by
  have orbit (n : ℕ) : a n = b n := by
    induction n with
    | zero => exact h
    | succ n ih =>
      have e : F (a n) (a n) = F (b n) (b n) := by rw [ih]
      rw [ha, hb] at e
      simpa [realGuest] using e
  funext n
  have e : F (a n) (a (n+1)) = F (b n) (b (n+1)) := by rw [orbit, orbit]
  rw [ha, hb, orbit] at e
  have bits := b.injective e
  cases hη : η n <;> cases hξ : ξ n <;>
    simp [realGuest, hη, hξ] at bits ⊢

/-- Pad each countable guest to the label cardinal and inject the reals
into the host by choosing the image of the generator. -/
theorem continuum_le_model {k : Cardinal.{u}} (hk : ℵ₀ ≤ k)
    (hu : ModelUniversal (Label k)) : 𝔠 ≤ k := by
  classical
  obtain ⟨F, hF⟩ := hu
  have : Infinite (Label k) := aleph0_le_mk_iff.mp (by rw [label_card]; exact hk)
  let a := Infinite.natEmbedding (Label k)
  have copy (η : ℕ → Bool) : Embeds (realGuest η) F := by
    let r := Function.invFun a
    have hr : Function.LeftInverse r a := Function.leftInverse_invFun a.injective
    obtain ⟨e, he⟩ := hF (fun x y => a (realGuest η (r x) (r y)))
    refine ⟨a.trans e, fun i j => ?_⟩
    change F (e (a i)) (e (a j)) = e (a (realGuest η i j))
    simp only [he, hr i, hr j]
  choose e he using copy
  have inj : Function.Injective (fun η => e η 0) :=
    fun η ξ => generator_determines_real (he η) (he ξ)
  simpa [mk_arrow, label_card] using lift_mk_le_lift_mk_of_injective inj

/-- Pack the two independent labels into a single point. On countable
sequences the host reads row n+1 to compute row n of the product. Row
zero of the embedding keeps the original point, ensuring injectivity. -/
theorem model_of_sierpinski {k : Cardinal.{u}} (hk : ℵ₀ ≤ k)
    (he : k ^ ℵ₀ = k) (hu : Sierpinski (Label k)) : ModelUniversal (Label k) := by
  classical
  obtain ⟨G, hG⟩ := (common_iff_separate hk).mpr hu
  obtain ⟨q⟩ : Nonempty ((ℕ → Label k) ≃ Label k) :=
    Cardinal.eq.mp (by rw [mk_arrow, lift_uzero, mk_nat, lift_aleph0, label_card, he])
  let shift (x y : ℕ → Label k) (n : ℕ) := G (x (n+1)) (y (n+1))
  refine ⟨fun x y => q (shift (q.symm x) (q.symm y)), fun A => ?_⟩
  choose a ha using hG
  let step (f : Label k → Label k) := a (fun u v => f (A u v))
  have read (f : Label k → Label k) (x y : Label k) :
      G (step f x) (step f y) = f (A x y) := ha _ x y
  let rows (x : Label k) (n : ℕ) := (step^[n] id) x
  have inject : Function.Injective (fun x => q (rows x)) :=
    fun _ _ h => congrFun (q.injective h) 0
  refine ⟨⟨_, inject⟩, fun x y => ?_⟩
  change q (shift (q.symm (q (rows x))) (q.symm (q (rows y)))) = q (rows (A x y))
  rw [q.symm_apply_apply, q.symm_apply_apply]
  apply congrArg q
  funext n
  simp only [shift, rows, Function.iterate_succ_apply', read]

end InvariantsUniversality.FixedMoving

#print axioms InvariantsUniversality.FixedMoving.continuum_le_model
#print axioms InvariantsUniversality.FixedMoving.model_of_sierpinski
