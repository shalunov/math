import RealRowLength1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Norm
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
variable {T ν mapping base test : S.{u}} {l : Digit.{u} k → S.{u}}

variable {clk : Clock (segment M ℵ₀)} {code : ResultCode M V κ Rl}
  {axes : DomainsOn V (segment M ℵ₀) Θ (segment M κ)}
  {L' : Line V clk X} {op : Operations L'} {R' : Rules c W clk}
  {D' : Coordinates R' op U}

theorem real_support_omission_17_9_5 (alg : Algebra D') (read : Spikes D' E₀)
    (hE : E₀ ∈ V) (fn : SetFunction W U E₀)
    (hp : 2 < r₁) (law : R'.good = Bundle (segment M ℵ₀) Θ V bank)
    (b : TableBank H code clk Θ J I Z₀ r bank)
    (idx : Cells axes I W) (emb : EmbeddingTest code H clk Θ T J mapping base Y test bank W)
    (metric : Images.MetricGuest V clk (tuple U alg.zero alg.plus alg.negative o Z δ) δ Z) :
    letI := group R' r₁ hp
    ∀ q : Evaluation V clk U alg.square alg.zero alg.plus alg.negative Z δ
      (normAddGroupNorm (Site W →₀ ℝ)), q.val = D'.val →
      Omitted V clk T (tuple U alg.zero alg.plus alg.negative o Z δ) := by
  let _ := group R' r₁ hp
  intro q eq t ht d e s alt E h
  obtain ⟨_,_,_,_,_,_,_,u⟩ := emb t ht d e s alt
  obtain ⟨ν,gauge,_,_,j,_,v⟩ := u _ _ _ E metric h
  obtain ⟨_,_,_,_,edge,_,_,sl,_,hx,_,_,ty,_,row,_,hw,z,hz,sum,t,value,i,_,bad⟩ :=
    (v E₀ ⟨hE,fn⟩ r₁ hp).1
  have cut := (gauge.graph.2 _ hz _ (typed gauge.graph.1 value).2).mp value
  have r := q.compare alg.zero z t cut
  rw [q.zero,eq,zero_sub] at r
  change Strict clk t ‖-D'.val z‖ at r
  rw [norm_neg] at r
  change Strict clk t (length R' r₁ (D'.val z)) at r
  have lengthEq := realRowLength alg read hp law b idx sl edge hw hx row ty sum
  apply bad
  rw [← lengthEq]
  simpa only [dyad,Nat.cast_one] using r.test 1 i

end IU1795.Ordinary.Norm
end
