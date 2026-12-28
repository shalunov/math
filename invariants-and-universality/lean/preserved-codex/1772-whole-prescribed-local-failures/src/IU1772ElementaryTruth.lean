import IU1772AlgebraSite
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Elementary
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def ElementaryIn (Y U : ZFSet.{u}) :=
  Y ⊆ U ∧ ∀ φ v, Params Y v → (Holds Y v φ ↔ Holds U v φ)

def Witness (Y U : ZFSet.{u}) :=
  ∀ φ v, Params Y v → Holds U v (.ex φ) → ∃ x ∈ Y, Holds U (push x v) φ

theorem tarski (sub : Y ⊆ U) (h : Witness Y U) : ElementaryIn Y U := by
  refine ⟨sub,?_⟩
  intro φ
  induction φ with
  | eq _ _ | mem _ _ => exact fun _ _ => Iff.rfl
  | conj _ _ a b => exact fun v l => and_congr (a v l) (b v l)
  | neg _ a => exact fun v l => not_congr (a v l)
  | ex φ ih =>
    intro v l
    constructor
    · rintro ⟨x,m,p⟩
      exact ⟨x,sub m,(ih _ (l.cons m)).mp p⟩
    intro k
    obtain ⟨x,m,p⟩ := h φ v l k
    exact ⟨x,m,(ih _ (l.cons m)).mpr p⟩

def width : Sentence → Nat
  | .eq i j | .mem i j => max i j + 1
  | .conj a b => max (width a) (width b)
  | .neg a | .ex a => width a

def Agree (k : Nat) (a b : Nat → ZFSet.{u}) := ∀ i, i < k → a i = b i

theorem Agree.more {k} {a b : Nat → ZFSet.{u}} (h : Agree k a b) (x : ZFSet.{u}) :
    Agree k (push x a) (push x b) := by
  intro i l
  cases i with
  | zero => rfl
  | succ i => exact h _ (Nat.lt_of_succ_lt l)

theorem locality (U : ZFSet.{u}) (φ : Sentence) {a b : Nat → ZFSet.{u}}
    (l : Agree (width φ) a b) : Holds U a φ ↔ Holds U b φ := by
  induction φ generalizing a b with
  | eq i j | mem i j =>
    rw [Holds,Holds,l i (Nat.lt_succ_of_le (Nat.le_max_left i j)),
      l j (Nat.lt_succ_of_le (Nat.le_max_right i j))]
  | conj φ ψ h k =>
    exact and_congr (h (fun i m => l _ (lt_of_lt_of_le m (Nat.le_max_left _ _))))
      (k (fun i m => l _ (lt_of_lt_of_le m (Nat.le_max_right _ _))))
  | neg _ h => exact not_congr (h l)
  | ex _ h =>
    rw [Holds,Holds]
    exact exists_congr fun x => and_congr_right fun _ => h (l.more x)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Elementary
end
