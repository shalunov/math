import IU1772StationCodeFormula
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.StationCode
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
theorem section_unique (W : Space N) (um : U ∈ N)
    (p : ∀ x ∈ N, x ∈ U ↔ SmallObject N χ x) : U = sectionH N χ := by
  ext z
  rw [section_iff W]
  refine ⟨fun m => (p _ (W.down um m)).mp m,fun m => ?_⟩
  have h : z ∈ N := by
    obtain ⟨v,k,_,l,_⟩ := m
    exact W.down k l
  exact (p _ h).mpr m

theorem read (W : Space N) (um : sectionH N χ ∈ N)
    (tm : T ∈ N) (ts : T ⊆ H) (tr : Relative.Reads H D R T)
    (l : ∀ x, InBest N O C n t (sectionH N χ) (insert D X) T j χ V D J s x ↔ x ∈ A) :
    Entry N O C n t X j χ V D J s H R i z ↔
      ∃ y ∈ sectionH N χ, z = pair i y ∧ z ∈ A := by
  constructor
  · rintro ⟨U,u,k,T',_,w,r,⟨y,v,b⟩,m⟩
    have eq := section_unique W u k
    have tt := Relative.Reads.unique (show T' ⊆ H from fun _ a => w _ a) ts r tr
    subst U T'
    exact ⟨y,v,b,(l _).mp m⟩
  rintro ⟨y,v,b,m⟩
  exact ⟨_,um,fun _ _ => section_iff W,T,tm,fun _ h => ts h,tr,⟨y,v,b⟩,(l _).mpr m⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.StationCode
end
