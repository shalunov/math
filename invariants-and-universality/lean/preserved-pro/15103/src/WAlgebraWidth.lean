import WLowerA
import WAUpper

/-! The two varieties use the same bilinear-map formulation. True selects the
alternating Lie bracket. False selects nonunital associative multiplication. -/
universe u v
open Cardinal
namespace Width
variable {k : Type u} [Field k]

def Law (lie : Bool) {A : Type v} [AddCommGroup A] [Module k A]
    (m : A →ₗ[k] A →ₗ[k] A) : Prop :=
  if lie then (∀ x, m x x = 0) ∧
    (∀ x y t, m (m x y) t + m (m y t) x + m (m t x) y = 0)
  else ∀ x y t, m (m x y) t = m x (m y t)

def AlgebraHost (lie : Bool) (I : Type u) {H : Type v} [AddCommGroup H] [Module k H]
    (h : H →ₗ[k] H →ₗ[k] H) : Prop :=
  Law lie h ∧ ∃ (Q : Type v) (_add : AddCommGroup Q) (_mod : Module k Q)
    (q : Q →ₗ[k] Q →ₗ[k] Q) (π : H →ₗ[k] Q),
    Law lie q ∧ Function.Surjective π ∧ (∀ x y, π (h x y) = q (π x) (π y)) ∧
    (∀ x, π x = 0 → ∀ y, h x y = 0 ∧ h y x = 0) ∧ SmallBase q I

variable {A I : Type u} [AddCommGroup A] [Module k A] {m : A →ₗ[k] A →ₗ[k] A}

def AlgebraExclusion (lie : Bool) (m : A →ₗ[k] A →ₗ[k] A) (I : Type u) : Prop :=
  ∀ (H : Type v) [AddCommGroup H] [Module k H] (h : H →ₗ[k] H →ₗ[k] H),
    AlgebraHost lie I h → ∀ e : A →ₗ[k] H,
      (∀ x y, e (m x y) = h (e x) (e y)) → ¬ Function.Injective e

theorem algebra_exclusion [Infinite I] (lie : Bool) (d : AlgDiag m I) :
    AlgebraExclusion.{u,v} lie m I := by
  intro H _ _ h host e mul inj
  obtain ⟨_, Q, add, mod, q, π, _, _, prod, ker, D⟩ := host
  refine alg_obstruction d D (π.comp e) ?_ ?_
  · intro x y
    simp only [LinearMap.comp_apply, mul, prod]
  · intro x hx y
    apply inj
    rw [mul, map_zero]
    exact (ker _ hx _).1

/-- The span of all left-normed products of length three. -/
def third (m : A →ₗ[k] A →ₗ[k] A) : Submodule k A :=
  Submodule.span k {w | ∃ x y t, m (m x y) t = w}

def ClassThree (m : A →ₗ[k] A →ₗ[k] A) : Prop :=
  Module.rank k (third m) = 1 ∧ ∀ x ∈ third m, ∀ y, m x y = 0 ∧ m y x = 0

theorem cubic [Nonempty I] (d : AlgDiag m I) {z : A} (nz : z ≠ 0)
    (central : ∀ y, m z y = 0 ∧ m y z = 0)
    (triples : ∀ x y t, ∃ c : k, m (m x y) t = c • z) : ClassThree m := by
  have eq : third m = Submodule.span k ({z} : Set A) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,y,t,rfl⟩
      obtain ⟨c,hc⟩ := triples x y t
      exact Submodule.mem_span_singleton.mpr ⟨c,hc.symm⟩
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      obtain ⟨a,b,w,t,diag,_,move⟩ := d
      obtain ⟨i⟩ := ‹Nonempty I›
      have hw : m w t ∈ third m := by
        apply Submodule.subset_span
        exact ⟨a i,b i,t,by rw [diag]⟩
      obtain ⟨c,hc⟩ := triples (a i) (b i) t
      rw [diag] at hc
      have cn : c ≠ 0 := fun h => move (by rw [hc,h,zero_smul])
      simpa only [hc, inv_smul_smul₀ cn] using (third m).smul_mem c⁻¹ hw
  unfold ClassThree
  rw [eq]
  constructor
  · have hz : LinearIndepOn k id ({z} : Set A) := (linearIndepOn_singleton_iff k).mpr nz
    rw [rank_span_set hz, mk_singleton]
  · intro x hx y
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
    simp [map_smul, (central y).1, (central y).2]

end Width
