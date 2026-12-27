import InhabitedCells1795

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

def ExactOrder (d : Weight.Raw.{u}) (q : ℕ) :=
  ∃ x ∈ d.X, Multiple d x q d.e ∧ ∀ k, Multiple d x k d.e → q ∣ k

theorem primePeriod {q : ℕ} (hq : q.Prime) [NeZero q]
    {d' : Weight.Raw.{u}} (R₁ : Rules c W N)
    (h : Space V W N (ZMod q) U₀ E₀ P₀ A₀ D₀ I₀)
    (price : Distance R₁ (ZMod q) U₀ P₀ Z δ)
    (hx : a ∈ W)
    (old : Images.MetricGuest V N (tuple U₀ (N.tick 0) A₀ I₀ o Z δ) δ Z)
    (new₁ : Images.AdditiveGuest V d')
    (emb : Images.TopEmbedding V (tuple U₀ (N.tick 0) A₀ I₀ o Z δ) d' f)
    (kill : Killed d' q) : ExactOrder d' q := by
  have : Fact (1 < q) := ⟨hq.one_lt⟩
  obtain ⟨m,read⟩ := evaluateSpace R₁ h price
  let : NormedAddCommGroup (Site W →₀ ZMod q) :=
    (packingNorm (F := ZMod q) R₁).toNormedAddCommGroup
  let p₀ : Evaluation V N U₀ P₀ (N.tick 0) A₀ I₀ Z δ
      (normAddGroupNorm (Site W →₀ ZMod q)) := m
  obtain ⟨_,all,_,_,_,inj,sp,_⟩ := h
  obtain ⟨v,hv,e⟩ := (inj.1.2 _ hx).1
  obtain ⟨x,hx',w⟩ := (emb.inj.1.2 _ hv).1
  have one : p₀.val v (pt hx) = 1 :=
    (((all _).mp hv).2.atKey R₁.down a).unique
      ((atRep hx _).mp (read _ hv (pt hx))) (.inr ⟨one_ne_zero,((sp _ hx _ hv).mp e).1⟩)
  refine ⟨_,hx',(kill _ hx').1,fun k t => ?_⟩
  obtain ⟨y,hy,u,vz⟩ := unitMultiple old.toAdditiveGuest new₁ emb hv w k t
  have s := ((multiple (o := o) p₀ hv k).2 _).mp u
  have eq := s.2.symm.trans (((p₀.same _ hy _ p₀.unit).mp vz).trans p₀.zero)
  have r := DFunLike.congr_fun eq (pt hx)
  rw [Finsupp.smul_apply,one,nsmul_eq_mul,mul_one,Finsupp.zero_apply] at r
  exact (ZMod.natCast_eq_zero_iff k q).mp r

end IU1795.Ordinary.Density
end
