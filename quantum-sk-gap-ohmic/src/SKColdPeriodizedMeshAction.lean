module
public import SKColdNormalizedLatticeCover
public import SKColdCurrentCyclicMesh

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators Classical ENNReal
namespace SKCold.Current

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]

/-- The exact finite periodization induced by the two orientations of every
positive displacement label, with the same coefficient in both orientations. -/
def periodizedRange (d : I → G) (J : I → ℝ) (a b : G) : ℝ :=
  ∑ i, ((if b=a+d i then J i else 0)+(if b=a-d i then J i else 0))

theorem shift_mirror_sum (σ : G → ℝ) (d : G) (j : ℝ) :
    (∑ a, σ a*j*σ (a-d)) = ∑ a, σ a*j*σ (a+d) := by
  let e : G ≃ G := Equiv.addRight d
  calc
    _ = ∑ a, σ (e a)*j*σ (e a-d) :=
      (Equiv.sum_comp e (fun a => σ a*j*σ (a-d))).symm
    _ = _ := Finset.sum_congr rfl (fun a _ => by
      change σ (a+d)*j*σ (a+d-d)=σ a*j*σ (a+d)
      rw [add_sub_cancel_right]
      ring)

theorem periodizedRange_row (d : I → G) (J : I → ℝ) (σ : G → ℝ) (a : G) :
    (∑ b, σ a*periodizedRange d J a b*σ b) =
      ∑ i, (σ a*J i*σ (a+d i) + σ a*J i*σ (a-d i)) := by
  unfold periodizedRange
  simp only [Finset.mul_sum,Finset.sum_mul,add_mul,mul_add]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single (a+d i)]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  · rw [Finset.sum_eq_single (a-d i)]
    · simp
    · intro b _ hb
      simp [hb]
    · simp

/-- Ordered symmetric periodization contributes exactly the sparse positive
edge action with half-normalization (no spurious factor of two). -/
theorem periodizedRange_halfAction (d : I → G) (J : I → ℝ) (σ : G → ℝ) :
    (∑ a, ∑ b, σ a*periodizedRange d J a b*σ b)/2 =
      ∑ a, ∑ i, σ a*J i*σ (a+d i) := by
  simp_rw [periodizedRange_row]
  have h : (∑ a, ∑ i, σ a * J i * σ (a-d i)) =
      ∑ a, ∑ i, σ a * J i * σ (a+d i) := by
    rw [Finset.sum_comm,Finset.sum_comm (s := (Finset.univ : Finset G))]
    exact Finset.sum_congr rfl (fun i _ => shift_mirror_sum σ (d i) (J i))
  simp_rw [Finset.sum_add_distrib] at *
  rw [h]
  ring

abbrev PeriodicLabels (r : ℕ) (I : Type) := ZMod r × I

def periodOrbit {r : ℕ} (d : I → ℕ) (e : PeriodicLabels r I) : Orbit r :=
  ⟨e.1,d e.2⟩

omit [Fintype I] in
theorem periodOrbit_tag_injective {r : ℕ} (d : I → ℕ) :
    Function.Injective (fun e : PeriodicLabels r I => (periodOrbit d e,e.2)) := by
  intro a b h
  exact Prod.ext (congrArg (fun x : Orbit r × I => x.1.start) h)
    (congrArg (fun x : Orbit r × I => x.2) h)

variable {r : ℕ} [NeZero r]

/-- This identifies the right graph of the actual finite normalized cover
with the symmetric periodized retarded action, retaining all parallel orbit
labels. Loop labels can be dropped separately because each spin square is one. -/
theorem periodicOrbit_bondAction (d : I → ℕ) (J : I → ℝ) (σ : ZMod r → Parity) :
    bondAction (Orbit.start ∘ periodOrbit d) (Orbit.finish ∘ periodOrbit d)
      (fun e : PeriodicLabels r I => J e.2) σ =
      (∑ a, ∑ b, spinChar (σ a)*
        periodizedRange (fun i => (d i : ZMod r)) J a b*spinChar (σ b))/2 := by
  rw [periodizedRange_halfAction]
  unfold bondAction
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro i _
  change J i*spinChar (σ a+σ (a+(d i:ZMod r)))=_
  rw [spinChar_add]
  ring

end SKCold.Current
end

#print axioms SKCold.Current.periodizedRange_halfAction
#print axioms SKCold.Current.periodicOrbit_bondAction
