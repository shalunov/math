module
public import FixedBorelIntegralTensorExact

@[expose] public section
namespace InvariantsUniversality.BorelCycles
open scoped Classical Coordinates LevelDivision.Code LevelDivision SuccessiveRoots Cardinal
open Function MeasureTheory Coordinates SuccessiveRoots LevelDivision LevelDivision.Code BorelTensors
open IU.Root.Ch17.JointGroups
noncomputable section

/-! §16.2.6, iteration. The two direct summands of D used by the
integral tensor construction are read on different coordinates. -/

namespace DivisibleFactor

def projectQ : FixedAmbient →+ (CantorLex →₀ ℚ) :=
  Finsupp.mapRange.addMonoidHom (AddMonoidHom.fst ℚ RationalCircle)

def includeQ : (CantorLex →₀ ℚ) →+ FixedAmbient :=
  Finsupp.mapRange.addMonoidHom (AddMonoidHom.inl ℚ RationalCircle)

theorem projectQ_includeQ (q : CantorLex →₀ ℚ) : projectQ (includeQ q) = q := by
  ext x
  rfl

theorem projectTorsion_embed (t : TorsionValues CantorLex) :
    projectTorsion (embedTorsion t) = t := by
  ext x
  rfl

theorem projectQ_measurable : Measurable projectQ :=
  finsupp_mapRange_measurable cantorLex_measurable_lt (Prod.fst : ℚ × RationalCircle → ℚ)
    rfl measurable_fst

theorem projectTorsion_measurable : Measurable (projectTorsion (X := CantorLex)) :=
  finsupp_mapRange_measurable cantorLex_measurable_lt
    (Prod.snd : ℚ × RationalCircle → RationalCircle) rfl measurable_snd

/-- The extra slot carries the passive copy of D. Each stratum has two
slots so the two occurrences of R are independent. -/
abbrev Slot (n : ℕ) := Option (Finset (Fin (n+1)) × Bool)

theorem slots (n : ℕ) : ∃ p : ℕ → Slot n, Surjective p :=
  exists_surjective_nat (Slot n)

variable {n : ℕ} {R V P : Type} [AddCommGroup R] [AddCommGroup V] [AddCommGroup P]

abbrev Row (R V P : Type) := FixedAmbient × R × V × P

/-- Layout of the input used by the public integral tensor. -/
abbrev Input (n : ℕ) (R V : Type) :=
  (Finset (Fin (n+1)) → (CantorLex →₀ ℚ) × (TorsionValues CantorLex × R) × (V × R)) ×
    FixedAmbient

def fill (x : Input n R V) : Slot n → Row R V P
  | none => (x.2, 0, 0, 0)
  | some (J, false) => (includeQ (x.1 J).1, (x.1 J).2.1.2, 0, 0)
  | some (J, true) => (embedTorsion (x.1 J).2.1.1, (x.1 J).2.2.2, (x.1 J).2.2.1, 0)

def store (p : ℕ → Slot n) : Input n R V →ₗ[ℤ] (ℕ → Row R V P) :=
  (AddMonoidHom.mk' (fun x : Input n R V => fun j => (fill x (p j) : Row R V P)) (by
    intro x y
    funext j
    rw [Pi.add_apply]
    rcases p j with _ | ⟨J,_|_⟩ <;>
      simp only [fill, Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.mk_add_mk,
        add_zero, map_add])).toIntLinearMap

def read (s : Slot n → ℕ) : (ℕ → Row R V P) →ₗ[ℤ] Input n R V :=
  (AddMonoidHom.mk' (fun x : ℕ → Row R V P =>
    ((fun J => (projectQ (x (s (some (J,false)))).1,
      (projectTorsion (x (s (some (J,true)))).1, (x (s (some (J,false)))).2.1),
      ((x (s (some (J,true)))).2.2.1, (x (s (some (J,true)))).2.1))),
      (x (s none)).1)) (by
    intro x y
    refine Prod.ext (funext fun J => ?_) rfl
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.mk_add_mk, map_add])).toIntLinearMap

theorem read_store {p : ℕ → Slot n} (hp : Surjective p) (x : Input n R V) :
    read (surjInv hp) (store (P := P) p x) = x := by
  apply Prod.ext
  · funext J
    have project (t : Slot n) : store (P := P) p x (surjInv hp t) = fill x t := by
      change (fill x (p (surjInv hp t)) : Row R V P) = _
      rw [surjInv_eq hp]
    let y := store (P := P) p x
    let a := surjInv hp (some (J,false))
    let b := surjInv hp (some (J,true))
    change (projectQ (y a).1, (projectTorsion (y b).1, (y a).2.1),
      ((y b).2.2.1, (y b).2.1)) = x.1 J
    simp only [a,b,y,project,fill,projectQ_includeQ,projectTorsion_embed]
  · change (fill x (p (surjInv hp none)) : Row R V P).1 = x.2
    rw [surjInv_eq hp]
    rfl

theorem read_measurable [MeasurableSpace R] [MeasurableSpace V] [MeasurableSpace P]
    (s : Slot n → ℕ) : Measurable (read (R := R) (V := V) (P := P) s) := by
  let m (t : Slot n) := (measurable_pi_apply (s t) :
    Measurable (fun x : ℕ → Row R V P => x (s t)))
  exact (Measurable.of_eval fun J =>
    let a := m (some (J,false))
    let b := m (some (J,true))
    (projectQ_measurable.comp a.fst).prodMk
      (((projectTorsion_measurable.comp b.fst).prodMk a.snd.fst).prodMk
        (b.snd.snd.fst.prodMk b.snd.fst))).prodMk (m none).fst

end DivisibleFactor

open KunenBorel
set_option synthInstance.maxSize 256
set_option maxHeartbeats 800000

/-- The D-valued factor in Theorem 16.2.6. Use the fixed integral form
from Theorem 16.2.1 with its input projections from L^ω. P is arbitrary,
since no rational record is needed on this factor. -/
theorem fixed_divisible_factor (P : Type) [AddCommGroup P] [MeasurableSpace P]
    {K : Type} (hk : ℵ₀ ≤ #K) (hkc : #K ≤ Cardinal.continuum) (hK : Kunen K) (n : ℕ) :
    ∃ F : MultilinearMap ℤ
        (fun _ : Fin (n+1) => ℕ → FixedAmbient × RAxis × H UAxis × P) FixedAmbient,
      Measurable F ∧ ∀ (A : Fin (n+1) → Type) [∀ i, AddCommGroup (A i)],
        (∀ i, #(A i) ≤ #K) → ∀ f : MultilinearMap ℤ A FixedAmbient,
        ∃ e : ∀ i, A i →ₗ[ℤ] (ℕ → FixedAmbient × RAxis × H UAxis × P),
          ∀ x, F (fun i => e i (x i)) = f x := by
  obtain ⟨G, mG, hG⟩ := fixed_borel_integral_tensor hk hkc hK n
  obtain ⟨p, hp⟩ := DivisibleFactor.slots n
  let W := ℕ → FixedAmbient × RAxis × H UAxis × P
  let q : W →ₗ[ℤ] TensorInput n := DivisibleFactor.read (surjInv hp)
  let j : TensorInput n →ₗ[ℤ] W := DivisibleFactor.store p
  have mq : Measurable q := DivisibleFactor.read_measurable (surjInv hp)
  have qj : LeftInverse q j := DivisibleFactor.read_store (P := P) hp
  refine ⟨G.compLinearMap (M₁ := fun _ => W) (fun _ => q),
    mG.comp (Measurable.of_eval fun i => mq.comp (measurable_pi_apply i)), ?_⟩
  intro A _ hA f
  obtain ⟨e, _, he⟩ := hG A hA f
  refine ⟨fun i => j.comp (e i), fun x => ?_⟩
  exact (congrArg G (funext fun i => qj (e i (x i)))).trans (he x)

#print axioms fixed_divisible_factor
end
end InvariantsUniversality.BorelCycles
