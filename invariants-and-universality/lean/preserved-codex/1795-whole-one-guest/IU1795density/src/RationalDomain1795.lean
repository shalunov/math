import RationalStorage1795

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

variable (D₁ : Coordinates R₁ ops U)

theorem depot : ∃ Y f, Depot D₁ Y f := by
  obtain ⟨P,hp,sq⟩ := c.prod R₁.inside R₁.omega
  obtain ⟨Q,hq,sub⟩ := c.power hp
  have d : Relation c (Recode ops W) := recodeD ops R₁.inside
  obtain ⟨Y,hy,t⟩ := separate c hq (fun g => ∃ v ∈ U, Recode ops W g v)
    ((con c D₁.inside).some (d (var c).wk (var c)))
  have maps : MapsTo Y U (Recode ops W) :=
    fun _ h => ⟨((t _).mp h).2,fun _ u _ v => recodeUnique D₁ u v⟩
  obtain ⟨f,hf,fn,r⟩ := d.graph hy D₁.inside maps
  refine ⟨_,_,hy,?_,hf,fn,?_,?_⟩
  · intro g hg
    obtain ⟨_,_,u⟩ := ((t _).mp hg).2
    exact u.1
  · intro v hv h
    obtain ⟨g,hg,u⟩ := recode D₁ hv h
    obtain ⟨_,_,ss,_,gn⟩ := u.1
    have hq' : g ∈ Q := by
      apply (sub _ hg).mpr
      apply PSet.subset_iff.mpr
      intro x hx
      obtain ⟨a,ha,i,hi,e⟩ := gn.1 _ hx
      exact (sq _).mpr ⟨_,ss _ ha,_,hi,e⟩
    have hY := (t _).mpr ⟨hq',_,hv,u⟩
    exact ⟨_,hY,(r _ hY _ hv).mpr u⟩
  intro g v h i
  obtain ⟨hy,hv⟩ := typed fn h
  by_cases l : D₁.val v i = 0
  · exact ⟨0,by simp [l]⟩
  have z := (D₁.read _ hv)
  obtain ⟨a,ha,e⟩ := z.available i
  obtain ⟨j,hj,_,u⟩ := (((r _ hy _ hv).mp h).2 _ (repMem i) _ ha).mp
    ((z.atKey _ _ ha).mpr ⟨l,e⟩)
  obtain ⟨b,k⟩ := enumRat N hj
  exact ⟨b,(ops.atRat _ _ ((shift k).mp u)).symm.trans e⟩

end IU1795.Ordinary.Density
end
