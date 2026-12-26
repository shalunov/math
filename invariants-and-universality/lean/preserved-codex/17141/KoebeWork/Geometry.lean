import KoebeWork.Links
import KoebeWork.Exact
import KoebeWork.AngleTurn

/-! Signed angle contributions. At the three boundary vertices the negative
outer face has the prescribed angles -π/3. At an interior vertex the total
is 2π. No side length of the outer triangle is prescribed in advance. -/
namespace PlanarHost.PackingData
open Finset SimpleGraph Real
open scoped Classical
noncomputable section
universe u
variable {V : Type u} {G : SimpleGraph V} {a b c : V} (P : PackingData G a b c)

def outside : G.Dart := ⟨(a,b), P.edge _ _ _ P.outer⟩

@[simp] theorem outside_fst : P.outside.fst = a := rfl
@[simp] theorem outside_snd : P.outside.snd = b := rfl
@[simp] theorem outside_rot : (P.rot P.outside).snd = c := P.third_eq _ P.outer

theorem onOuter (d : G.Dart) :
    P.face d = P.face P.outside ↔ P.Outer d.fst d.snd (P.rot d).snd := by
  rw [P.face_eq_iff]
  constructor
  · rintro (rfl|rfl|rfl) <;> simp [Outer]
  · rintro (⟨h,k,_⟩|⟨h,k,_⟩|⟨h,k,_⟩)
    · exact .inl (Dart.ext _ _ (Prod.ext h k))
    · exact .inr (.inl (Dart.ext _ _ (Prod.ext h (k.trans P.outside_rot.symm))))
    · exact .inr (.inr (Dart.ext _ _ (Prod.ext (h.trans P.outside_rot.symm)
        (k.trans (P.rot_two_snd P.outside).symm))))

def alpha (r : V → ℝ) (d : G.Dart) : ℝ :=
  cornerAngle (r d.fst) (r d.snd) (r (P.rot d).snd)

def beta (r : V → ℝ) (d : G.Dart) : ℝ :=
  if P.face d = P.face P.outside then -(π / 3) else P.alpha r d

def goal (x : V) : ℝ := if P.Boundary x then 0 else 2*π

theorem alpha_sum {r : V → ℝ} (hr : ∀ x, 0 < r x) (d : G.Dart) :
    P.alpha r d + P.alpha r (P.rot d) + P.alpha r (P.rot (P.rot d)) = π := by
  simp only [alpha, rot_fst, rot_two_snd, rot_three]
  exact cornerAngle_sum (hr _) (hr _) (hr _)

theorem beta_sum {r : V → ℝ} (hr : ∀ x, 0 < r x) (d : G.Dart) :
    P.beta r d + P.beta r (P.rot d) + P.beta r (P.rot (P.rot d)) =
      if P.face d = P.face P.outside then -π else π := by
  simp only [beta, face_rot]
  split
  · ring
  · exact P.alpha_sum hr _

theorem integrates [Finite V] (A : Type*) [AddCommGroup A] : P.Integrates A :=
  fun f hs hc => P.exactPotential f hs hc

variable [Fintype V]

def error (r : V → ℝ) (x : V) : ℝ :=
  (∑ d ∈ star (G:=G) x, P.beta r d) - P.goal x

def Balanced (r : V → ℝ) : Prop :=
  (∀ i, 0 < r i) ∧ ∀ x, P.error r x = 0

end
end PlanarHost.PackingData
