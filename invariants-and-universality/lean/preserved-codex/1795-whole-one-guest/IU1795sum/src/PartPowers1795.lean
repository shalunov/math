import SquareValues1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Total
open IU1795.Ordinary.Linear
open IU1795.Ordinary.Scalar
open IU1795.Ordinary.Size
open IU1795.Ordinary.Cauchy
open IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

variable {U P A₁ I δ Z e o Q X : S.{u}}

variable {S₀ F₀ R₀ T₀ Z₀ δ₀ : S.{u}}

variable {L : Line V N X} {ops : Operations L} {R₁ : Rules c W N}
    {x₀ y₀ z₀ : Site W →₀ ℝ}
variable {k : ℕ} {r₁ r₂ : ℝ} {D₁ : Coordinates R₁ ops U}

def PowerTerm (ops : Operations L) (v n d p z : S.{u}) :=
  ∃ t ∈ X, Squares ops v d t ∧ ∃ a ∈ X, NatAt ops n a ∧
    ∃ b ∈ X, pairSet a b ∈ ops.reciprocal ∧ ∃ m ∈ X, pairSet (pairSet t b) m ∈ ops.times ∧
    pairSet (pairSet m p) z ∈ ops.powers

theorem powerD (ops : Operations L) {p l : A → S.{u}} (hv : T c R x) (hn : T c R y)
    (hd : T c R z) (hp : T c R p) (hl : T c R l) :
    D c R (fun u => PowerTerm ops (x u) (y u) (z u) (p u) (l u)) :=
  (con c L.inside).some ((squaresD ops hv.wk hd.wk (var c)).and
    ((con c L.inside).some ((natAtD ops hn.wk.wk (var c)).and
      ((con c L.inside).some (((con c ops.inv.1).edge (var c).wk (var c)).and
        ((con c L.inside).some
          (((con c ops.mul.1).edge ((var c).wk.wk.wk.pair (var c).wk) (var c)).and
            ((con c ops.pow.1).edge ((var c).pair hp.wk.wk.wk.wk) hl.wk.wk.wk.wk))))))))

def singleTerm (R₁ : Rules c W N) (p : ℝ) (x : Site W →₀ ℝ) (l : Finset (Site W)) :=
  (∑ i ∈ l, IU179.Packing.squares (normAddGroupNorm ℝ) (rate R₁) x i) ^ (p/2)

theorem scaleSquare (R₁ : Rules c W N) (f : Site W →₀ ℝ) {l : Finset (Site W)}
    (e : n.Equiv (N.tick k)) (good : R₁.good n d) (h : Fourth.Holds d l) :
    (∑ i ∈ l, IU179.Packing.squares (normAddGroupNorm ℝ) (rate R₁) f i) =
      (∑ i ∈ l, f i ^ 2) * (k:ℝ)⁻¹ := by
  rw [IU179.Packing.real_squares,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have g := tickEq ((R₁.arity _ _ good _ (h.2 _ hi)).symm.trans e)
  change (rate R₁ i * f i) ^ 2 = _
  rw [mul_pow,rate,g,fee,← Real.rpow_two,← Real.rpow_mul (Nat.cast_nonneg _),
    show -(1/2 : ℝ) * 2 = -1 by norm_num,Real.rpow_neg_one,mul_comm]

end IU1795.Ordinary.Total
end
