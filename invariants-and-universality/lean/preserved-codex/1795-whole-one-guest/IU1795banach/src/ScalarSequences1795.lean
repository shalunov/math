import RealOmission1795
import Mathlib.Analysis.Normed.Module.Completion

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Banach
open IU1795.Ordinary.Norm
open IU1795.Ordinary.Total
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
variable {p Γ : S.{u}}

open scoped Classical
variable {T₁ ν mapping base test : S.{u}} {l : Digit.{u} k → S.{u}}

open Filter Topology
variable {α : Type (u+2)} [NormedAddCommGroup α] [NormedSpace ℝ α]
  {C₀ Y₀ B₀ : S.{u}}

variable (d₁ : Evaluation V N U P e A₁ I Z δ (normAddGroupNorm α))
  (q : Seqs d₁ C₀) (cl : Classes d₁ q Y₀)

structure ActionOn (L : Line V N X)
    (d₁ : Evaluation V N U P e A₁ I Z δ (normAddGroupNorm α)) (h : S.{u}) : Prop where
  inside : h ∈ V
  graph : ∃ t ∈ V, rectangle X U t ∧ SetFunction t U h
  atEdge : ∀ a b z, pairSet (pairSet a b) z ∈ h → d₁.val z = L.val a • d₁.val b

def ScalePoint (U h a f i z : S.{u}) :=
  ∃ b ∈ U, pairSet i b ∈ f ∧ pairSet (pairSet a b) z ∈ h

def ScaleSeq (O U h a f g : S.{u}) :=
  ∀ i ∈ O, ∀ z ∈ U, pairSet i z ∈ g → ScalePoint U h a f i z

def ScaleClass (O U h a b z : S.{u}) :=
  ∃ f ∈ b, ∃ g ∈ z, ScaleSeq O U h a f g

variable (u₁ : ActionOn L d₁ h)
include u₁
theorem scalePointD {i : A → S.{u}} (a : T c R x) (b : T c R y)
    (l : T c R i) (w : T c R z) :
    D c R (fun r => ScalePoint U h (x r) (y r) (i r) (z r)) :=
  (con c d₁.space).some ((b.wk.edge l.wk (var c)).and
      ((con c u₁.inside).edge (a.wk.pair (var c)) w.wk))

theorem scaleClassD (a : T c R x) (b : T c R y) (w : T c R z) :
    D c R (fun r => ScaleClass O U h (x r) (y r) (z r)) :=
  b.some (w.wk.some ((con c d₁.omega).all ((con c d₁.space).all
    (((var c).wk.wk.edge (var c).wk (var c)).imp
      (scalePointD d₁ u₁ a.wk.wk.wk.wk (var c).wk.wk.wk (var c).wk (var c))))))

theorem scaleLimit (hf : f ∈ C₀) (gn : SetFunction O U g) (u : ScaleSeq O U h a f g) :
    Tendsto (sample d₁ gn) atTop (𝓝 (L.val a • q.lim f)) := by
  have eq : sample d₁ gn = fun i => L.val a • sample d₁ (q.fn _ hf) i := by
    funext i
    obtain ⟨hz,v⟩ := atEdge N gn i
    obtain ⟨b,_,w,r⟩ := u _ (N.mem i) _ hz v
    rw [← ofEdge d₁ (q.fn _ hf) (.refl _) w]
    exact u₁.atEdge _ _ _ r
  rw [eq]
  exact (q.tends _ hf).const_smul _

theorem scaleVal (hb : b ∈ Y₀) (hd : d ∈ Y₀) (u : ScaleClass O U h a b d) :
    cl.val d = L.val a • cl.val b := by
  obtain ⟨f,hf,g,hg,v⟩ := u
  obtain ⟨s,r⟩ := (cl.mem _ hb _).mp hf
  obtain ⟨t,w⟩ := (cl.mem _ hd _).mp hg
  rw [r,w]
  exact tendsto_nhds_unique (q.tends _ t) (scaleLimit d₁ q u₁ s (q.fn _ t) v)

end IU1795.Ordinary.Banach
end
