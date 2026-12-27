import DenseImage1795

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

/-- The carrier, operations, topology, distance, dense subset and omission all use
the ordinary extension. Evaluation gives faithful numerical readback of these
objects and Analytic includes the internal norm, action and Clarkson witnesses. -/
def RealGuest (ops : Operations L) (p Θ T : S.{u}) :=
  ∃ U P e A₁ I Z δ o,
    Images.MetricGuest V N (tuple U e A₁ I o Z δ) δ Z ∧ InternallyComplete V N U δ Z ∧
    SmallWeight V o Θ ∧ SmallDensity V U o Θ ∧ Omitted V N T (tuple U e A₁ I o Z δ) ∧
    ∃ (α : Type (u+2)) (_ : NormedAddCommGroup α) (_ : NormedSpace ℝ α),
      ∃ d : Evaluation V N U P e A₁ I Z δ (normAddGroupNorm α), Analytic ops p d

variable {axes : DomainsOn V (segment M ℵ₀) (segment M θ) (segment M κ)}
  {clk : Clock (segment M ℵ₀)} {code : ResultCode M V κ Rl}
  {L' : Line V clk X} {op : Operations L'} {R' : Rules c W clk}
  {D' : Coordinates R' op U}

theorem realGuest (wr : WeightResult M V κ θ)
    (laws : Size.Laws M θ) (reg : Register M V θ (labels θ) R₀)
    (hq : OrderCode V clk Q) (th : Thresholds V clk Γ)
    (banked : TableBank H code clk (segment M θ) J I Z r bank)
    (idx : Cells axes I W)
    (emb : EmbeddingTest code H clk (segment M θ) T₁ J mapping base Y test bank W)
    (law : R'.good = Bundle (segment M ℵ₀) (segment M θ) V bank)
    (model : FiniteModel R' op) (hp : p ∈ X) (l : 2 < L'.val p) :
    RealGuest op p (segment M θ) T₁ := by
  obtain ⟨U,D,E,hE,inj,read,alg,_⟩ := model
  let _ := group R' (L'.val p) l
  let _ := linear R' (L'.val p) l
  obtain ⟨_,_,_,_,_,_,_,_,_,d₂,an,metric,complete,om,hf,fn,read',dense⟩ :=
    complete_analytic_17_9_5 (T₁ := T₁) alg wr.choice hq th hp l (fun _ _ _ metric =>
      real_support_omission_17_9_5 alg read hE inj.1 l law banked idx emb metric)
  obtain ⟨_,_,z⟩ := depot D
  obtain ⟨_,hh,hn,dh⟩ := denseRational D l z hf fn d₂ read' dense
  have ht := wr.prior.prior.donor.cardinals θ (by simp)
  have weight := Size.small metric reg c wr.choice R'.omega ht z.inside hh hn dh
    (fun _ ha _ hi => depotRep laws idx z ha hi)
  have size := denseImage metric reg c R'.omega ht z.inside hh hn dh
    (fun _ ha _ hi => depotRep laws idx z ha hi)
  exact ⟨_,_,_,_,_,_,_,_,metric,complete,weight,size,om,Completion (Site W →₀ ℝ),
    inferInstance,inferInstance,d₂,an⟩

end IU1795.Ordinary.Density
end
