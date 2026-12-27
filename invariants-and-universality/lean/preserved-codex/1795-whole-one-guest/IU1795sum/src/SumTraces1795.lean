import RealFiniteSpaces1795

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

def SumStep (O X add f g i : S.{u}) :=
  ∃ j ∈ O, next O i j ∧ ∃ a ∈ X, pairSet i a ∈ g ∧ ∃ b ∈ X, pairSet j b ∈ g ∧
    ∃ y ∈ X, pairSet i y ∈ f ∧ pairSet (pairSet a y) b ∈ add

def TotalOf (ops : Operations L) (n f d : S.{u}) :=
  ∃ m ∈ O, next O n m ∧ ∃ g ∈ V, SetFunction m X g ∧
    pairSet (N.tick 0) ops.zero ∈ g ∧ pairSet n d ∈ g ∧
    ∀ i ∈ n, SumStep O X ops.plus f g i

theorem sumStepD (ho : O ∈ V) (hx : X ∈ V) (ha : A₁ ∈ V)
    (f : T c R x) (g : T c R y) (i : T c R z) :
    D c R (fun r => SumStep O X A₁ (x r) (y r) (z r)) :=
  (con c ho).some ((nextD ho i.wk (var c)).and
    ((con c hx).some ((g.wk.wk.edge i.wk.wk (var c)).and
      ((con c hx).some ((g.wk.wk.wk.edge (var c).wk.wk (var c)).and
        ((con c hx).some ((f.wk.wk.wk.wk.edge i.wk.wk.wk.wk (var c)).and
          ((con c ha).edge ((var c).wk.wk.pair (var c)) (var c).wk))))))))

theorem totalD (ops : Operations L) (n : T c R x) (f : T c R y) (d : T c R z) :
    D c R (fun r => TotalOf ops (x r) (y r) (z r)) :=
  (con c L.omega).some ((nextD L.omega n.wk (var c)).and
    ((functionD (var c).wk (con c L.inside) (var c)).and
      (((var c).edge (con c (c.down L.omega (N.mem 0))) (con c (c.down L.inside ops.zeroIn))).and
        (((var c).edge n.wk.wk d.wk.wk).and
          (n.wk.wk.all (sumStepD L.omega L.inside ops.add.1 f.wk.wk.wk (var c).wk (var c)))))).existsV)

def prefixSum (v : Fin k → ℝ) (m : ℕ) :=
  ∑ i : Fin k, if i.val < m then v i else 0

theorem initial (v : Fin k → ℝ) : prefixSum v 0 = 0 := by simp [prefixSum]

theorem finalSum (v : Fin k → ℝ) : prefixSum v k = ∑ i, v i := by
  simp [prefixSum]

theorem step (v : Fin k → ℝ) (i : Fin k) :
    prefixSum v (i.val+1) = prefixSum v i.val + v i := by
  have u (j : Fin k) : (if j.val < i.val+1 then v j else 0) =
      (if j.val < i.val then v j else 0) + (if i = j then v j else 0) := by
    rcases lt_trichotomy j i with h|rfl|h
    · simp [h.ne',show j.val < i.val from h,show j.val < i.val+1 by omega]
    · simp
    simp [h.ne,show ¬j.val < i.val+1 by omega,show ¬j.val < i.val by omega]
  simp only [prefixSum,u,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

def Codes (L : Line V N X) (n f : S.{u}) (v : Fin k → ℝ) :=
  SetFunction n X f ∧ ∀ i : Fin k, ∃ y ∈ X, pairSet (N.tick i.val) y ∈ f ∧ L.val y = v i

end IU1795.Ordinary.Total
end
