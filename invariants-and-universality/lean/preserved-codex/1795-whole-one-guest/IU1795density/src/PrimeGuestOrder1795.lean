import PrimePeriod1795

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

variable {axes : DomainsOn V (segment M ℵ₀) (segment M θ) (segment M κ)}
  {clk : Clock (segment M ℵ₀)} {code : ResultCode M V κ Rl}
  {L' : Line V clk X} {op : Operations L'} {R' : Rules c W clk}
  {D' : Coordinates R' op U}

def PrimeWithOrder (V : S.{u}) (N : Clock O) (Θ T : S.{u}) (q : ℕ) :=
  ∃ X e a i o Z δ,
    Images.MetricGuest V N (tuple X e a i o Z δ) δ Z ∧
    InternallyComplete V N X δ Z ∧ Killed (tuple X e a i o Z δ) q ∧
    ExactOrder (tuple X e a i o Z δ) q ∧
    SmallWeight V o Θ ∧ SmallDensity V X o Θ ∧ Omitted V N T (tuple X e a i o Z δ)

theorem primeWithOrder (wr : WeightResult M V κ θ)
    (laws : Size.Laws M θ) (reg : Register M V θ (labels θ) R₀)
    (hq : OrderCode V clk Q)
    (banked : TableBank H code clk (segment M θ) J I Z r bank)
    (idx : Cells axes I W)
    (emb : EmbeddingTest code H clk (segment M θ) T₁ J mapping base Y test bank W)
    (law : R'.good = Bundle (segment M ℵ₀) (segment M θ) V bank)
    (pr : Primes R' T₁) (q : ℕ) (h : q.Prime) :
    PrimeWithOrder V clk (segment M θ) T₁ q := by
  let : NeZero q := ⟨h.ne_zero⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,space,dist,_⟩ := pr q h
  obtain ⟨_,old,_,_,_,_,_,_,_,_,metric,complete,kill,embedding,dense,om⟩ :=
    primeFinish h R' law banked idx emb space dist wr.choice hq
  obtain ⟨_,hx⟩ := inhabitedCells wr laws reg banked idx c
  have period := primePeriod h R' space dist hx old metric.toAdditiveGuest embedding kill
  have ht := wr.prior.prior.donor.cardinals θ (by simp)
  have weight := Size.small metric reg c wr.choice R'.omega ht space.1
    embedding.inside embedding.inj.1 dense (fun _ ha _ hi =>
      laws.eight _ _ (vectorRep laws R'.down idx (((space.2.1 _).mp ha).2)) (ordRep hi))
  have size := denseImage metric reg c R'.omega ht space.1
    embedding.inside embedding.inj.1 dense (fun _ ha _ hi =>
      laws.eight _ _ (vectorRep laws R'.down idx (((space.2.1 _).mp ha).2)) (ordRep hi))
  exact ⟨_,_,_,_,_,_,_,metric,complete,kill,period,weight,size,om⟩

end IU1795.Ordinary.Density
end
