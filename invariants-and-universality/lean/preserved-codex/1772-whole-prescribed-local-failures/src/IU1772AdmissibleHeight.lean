import IU1772StationCodeStation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Admissible
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def Envelope (H A U : ZFSet.{u}) := Transitive U ∧ H ⊆ U ∧ A ⊆ U
def Encloses (M H A χ : ZFSet.{u}) :=
  (∃ U ∈ M, Envelope H A U ∧ ∃ s ∈ M, Infinite M s ∧ Below M U s) →
    ∃ U ∈ M, Envelope H A U ∧ SmallIn M χ U
def Ample (M L P H A χ : ZFSet.{u}) :=
  L ∈ χ ∧ Infinite M χ ∧ Regular M χ ∧ SmallIn M χ P ∧
    (∃ s ∈ M, L ∈ s ∧ Infinite M s ∧ Below M (prod s s) s ∧ Next M s χ) ∧ Encloses M H A χ

variable {P : InternalForcing M}

theorem high_exists (W : Space M) (h : Hyp M D L) (o : Digits O) (om : O ∈ M)
    (ol : O ⊆ L) (hp : Indexed M P.carrier) (H A : ZFSet.{u}) :
    ∃ χ ∈ M, Ample M L P.carrier H A χ := by
  by_cases b : ∃ U ∈ M, Envelope H A U ∧ ∃ s ∈ M, Infinite M s ∧ Below M U s
  · obtain ⟨U,m,r,i⟩ := b
    obtain ⟨χ,cm,l,x,y,a,k,j⟩ := ample W h o om ol hp (U := U) ⟨m,i⟩
    exact ⟨χ,cm,l,x,y,a,j,fun _ => ⟨U,m,r,k⟩⟩
  obtain ⟨χ,cm,l,x,y,a,_,j⟩ := ample W h o om ol hp (base_index W h)
  exact ⟨χ,cm,l,x,y,a,j,fun k => (b k).elim⟩

theorem enclose (b : Ample M L P.carrier H A χ) (idx : Indexed M U) (u : Envelope H A U) :
    ∃ V ∈ M, Envelope H A V ∧ HighEnough P L V χ := by
  obtain ⟨l,x,y,a,j,d⟩ := b
  obtain ⟨V,m,q,k⟩ := d ⟨U,idx.1,u,idx.2⟩
  exact ⟨V,m,q,l,x,y,a,k,j⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Admissible
end
