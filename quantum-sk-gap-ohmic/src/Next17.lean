module
public import SKRight17

/- This file contains only questions and interface probes. No inhabitant of
the open proposition is introduced. The Hilbert space uses the countable
occupation basis indexed by the actual spin cube and every mode at every site. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Micro WardSpectral
open scoped ENNReal Classical
namespace SK.Next17

abbrev Mode (n m : ℕ) := Fin n × Fin (m+1)
abbrev Occ (n m : ℕ) := Mode n m → ℕ
abbrev Index (n m : ℕ) := Cube n × Occ n m
abbrev Space (n m : ℕ) := lp (fun _ : Index n m => ℝ) 2
abbrev Frame17 (n m : ℕ) := HilbertBasis (Index n m) ℝ (Space n m)

variable {n m : ℕ}

def coupling (β a w : ℝ) :=
  Real.sqrt ((2*a/β^2)*((1-Real.exp (-w*β))/(1+Real.exp (-w*β))))

def signed (s : Bool) : ℝ := if s then -1 else 1

/-- Matrix coordinates of the normal-ordered Hamiltonian on the finite
occupation core. Only the distinguished oscillator (mode 0 at each site)
is modulated. -/
def coord (Γ β : ℝ) (g : Sample n) (a w : Fin (m+1) → ℝ)
    (c : ℝ) (v : Space n m) (x : Cube n) (p : Occ n m) : ℝ :=
  (energy g x + ∑ j : Mode n m, w j.2 * (p j : ℝ)) * v (x,p)
    - Γ * (∑ i : Fin n, v (flip i x,p))
    + ∑ j : Mode n m,
      signed (x j.1) * coupling β (a j.2) (w j.2) * (if j.2=0 then c else 1) *
      (Real.sqrt (p j : ℝ) * v (x,Function.update p j (p j-1)) +
       Real.sqrt ((p j : ℝ)+1) * v (x,Function.update p j (p j+1)))

def spectral (Γ β : ℝ) (g : Sample n) (a w : Fin (m+1) → ℝ)
    (c : ℝ) (b : Frame17 n m) (E : Index n m → ℝ) : Prop :=
  (∃ L, ∀ k, L ≤ E k) ∧
  (∀ t : ℝ, 0 < t → Summable (fun k => Real.exp (-t*E k))) ∧
  (∀ k x p, coord Γ β g a w c (b k) x p = E k * b k (x,p))

def freeFactor (n : ℕ) (Γ β : ℝ) (w : Fin (m+1) → ℝ) :=
  partition (basis (0 : Cube n → ℝ) Γ) β *
    ∏ j : Mode n m, (1 - Real.exp (-β*w j.2))⁻¹

def mixedWeight (β s : ℝ) (b₀ b₁ : Frame17 n m) (E₀ E₁ : Index n m → ℝ)
    (ij : Index n m × Index n m) :=
  Real.exp (-s*E₀ ij.1) * Real.exp (-(β-s)*E₁ ij.2) *
    (inner ℝ (b₀ ij.1) (b₁ ij.2))^2

/-- R102 Ch6 line 151. Open simultaneous spectral form of the three trace
identities for finite physical probes. The mixed partition is in the
eigenbasis expansion of the two-slab trace. Interior lengths only. -/
def finiteSlabGoal : Prop :=
  ∀ (n m : ℕ), 0 < n → ∀ (Γ β : ℝ), 0 < Γ → ∀ hb : 0 < β,
    ∀ (g : Sample n) (a w : Fin (m+1) → ℝ), (∀ i, 0 < a i) → (∀ i, 0 < w i) →
    ∀ l r ε : ℝ, 0 ≤ l → l < r → r ≤ 1 → r-l < 1 →
    let θ := r-l
    let s := β*θ
    let c₀ := 1+ε*(1-θ)
    let c₁ := 1+ε*(0-θ)
    let c := fun x => if x ∈ Ioc l r then c₀ else c₁
    let B := ∑ i : Fin m, a i.succ • probeMark hb (w i.succ)
    let K := fun t : ℝ => B + (a 0*t^2) • probeMark hb (w 0)
    let C := freeFactor n Γ β w
    ∃ (M : Kern) (b₀ b₁ : Frame17 n m) (E₀ E₁ : Index n m → ℝ),
      (∀ᵐ v ∂clock2, M v = B v + a 0 * oscillator β (w 0) v * (c v.1*c v.2)) ∧
      spectral Γ β g a w c₀ b₀ E₀ ∧ spectral Γ β g a w c₁ b₁ E₁ ∧
      (∑' i, Real.exp (-β*E₀ i)) = C * volumeZ Γ β 1 0 (K c₀) g ∧
      (∑' j, Real.exp (-β*E₁ j)) = C * volumeZ Γ β 1 0 (K c₁) g ∧
      HasSum (mixedWeight β s b₀ b₁ E₀ E₁) (C * volumeZ Γ β 1 0 M g)

#check finiteSlabGoal
#print finiteSlabGoal
#print SK.RayPhysicalStatic
#print SK.RaySampledFloor
#print SK.RayPhysicalJoin
#print SK.RayAttachment
#print SK.RayMarkedCenter
#print SK.SecantUpper
#check SK.marked17_printed_secant
#print axioms SK.marked17_printed_secant
#check SK.ray_same_law_slope
#print axioms SK.ray_same_law_slope
#check SK.selected_strict_zero
#print axioms SK.selected_strict_zero
end SK.Next17
end
end
