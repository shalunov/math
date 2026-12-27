import RationalDomain1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Density
open IU1795.Ordinary.Banach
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

open UniformSpace

theorem denseRational (D₁ : Coordinates R₁ ops U) (hp : 2 < r₁)
    (z : Depot D₁ Y g) (hf : f ∈ V) (fn : SetFunction U Y₀ f) :
    letI := group R₁ r₁ hp
    ∀ d₂ : Evaluation V N Y₀ P₀ E₀ A₀ I₀ Z₀ δ₀ (normAddGroupNorm (Completion (Site W →₀ ℝ))),
      (∀ a d, pairSet a d ∈ f → d₂.val d = ↑(D₁.val a)) →
      (∀ a ∈ Y₀, ∀ ε : ℝ, 0 < ε → ∃ x ∈ U, dist (d₂.val a) ↑(D₁.val x) < ε) →
      ∃ h ∈ V, SetFunction Y Y₀ h ∧ DenseGraph Y Y₀ h N δ₀ Z₀ := by
  let _ := group R₁ r₁ hp
  intro d₂ read dense
  obtain ⟨h,hh,hn,t⟩ := chain c z.inside D₁.inside d₂.space z.graph z.fn hf fn
  refine ⟨_,hh,hn,fun a ha n k pos => ?_⟩
  have ε : 0 < dyad n k := by unfold dyad; positivity
  obtain ⟨x,_,b⟩ := dense _ ha _ (half_pos ε)
  obtain ⟨y,r,w⟩ := approximateReal R₁ hp (D₁.val x) _ (half_pos ε)
  obtain ⟨v,hv,e⟩ := realizeRat D₁ r
  obtain ⟨i,hi,u⟩ := z.all _ hv (by rwa [e])
  obtain ⟨l,hl,m⟩ := (fn.2 _ hv).1
  refine ⟨_,hi,_,hl,t _ _ _ u m,(readsBelow d₂ ha hl n k).mpr ?_⟩
  change ‖d₂.val a - d₂.val l‖ < _
  rw [← dist_eq_norm,read _ _ m,e]
  apply (dist_triangle _ (↑(D₁.val x) : Completion (Site W →₀ ℝ)) _).trans_lt
  rw [Completion.dist_eq]
  linarith

variable {axes : DomainsOn V (segment M ℵ₀) (segment M θ) K}
  {clk : Clock (segment M ℵ₀)}
  {L' : Line V clk X} {op : Operations L'} {R' : Rules c W clk}
  {D' : Coordinates R' op U}

theorem depotRep (laws : Size.Laws M θ) (idx : Cells axes I W)
    (z : Depot D' Y g) (hx : a ∈ Y) (hk : i ∈ segment M ℵ₀) :
    (labels θ).rep M (pairSet a i) := by
  obtain ⟨_,_,sub,fin,fn⟩ := z.coded _ hx
  have w := graphRep laws.six laws.seven (supportRows clk R'.down fin) fn
    (fun _ v => cellRep laws clk R'.down idx (sub _ v)) (fun _ v => ordRep v)
  exact laws.eight _ _ w (ordRep hk)

end IU1795.Ordinary.Density
end
