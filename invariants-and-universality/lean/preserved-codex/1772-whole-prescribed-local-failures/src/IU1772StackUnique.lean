import IU1772StackBits
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Stack
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
theorem bits_same (v : IsFunc D L V) (q : Directory M V U A r H Z)
    (hi : i ∈ D) (ik : i ∈ H) (e₁ : Bit N V U Z F x i a) (e₂ : Bit N V U Z F y i a)
    (l : pair i n ∈ V) (b : z ∈ n) : z ∈ x ↔ z ∈ y := by
  obtain ⟨g,_,⟨_,_,_,_,_,_,_,_,_,_,_,_,j⟩,k⟩ := q.2 _ ik
  obtain ⟨s,_,vs,d,_,ds,f,_,ft,K,_,c,m⟩ := e₁
  obtain ⟨t,_,vt,w,_,ws,h,_,ht,J,_,u,p⟩ := e₂
  rw [(k f).mp ft] at c
  rw [(k h).mp ht] at u
  rw [(v.2 i hi).unique vs l,step_one ds,j.2 _ _ _ c u] at m
  rw [(v.2 i hi).unique vt l,step_one ws] at p
  exact (m _ b).trans (p _ b).symm

theorem assembled_same (v : IsFunc D L V) (q : Directory M V U A r H Z)
    (sub : H ⊆ D) (ac : Accum L V T E H r) (xr : x ⊆ r) (yr : y ⊆ r)
    (a : Assembled N V U Z F H r x p) (b : Assembled N V U Z F H r y p) :
    x = y := by
  have rel (z) (zr : z ∈ r) : z ∈ x ↔ z ∈ y := by
    obtain ⟨i,k,n,t,e,l,w⟩ := ac z zr
    obtain ⟨d,h,_⟩ := a.1.2 i k
    have m := (pair_mem_prod.mp (a.1.1 h)).2
    exact bits_same v q (sub k) k (a.2 i k d m h) (b.2 i k d m h) l.2.2.2.1 w
  exact ZFSet.ext (fun z => ⟨fun k => (rel z (xr k)).mp k,fun k => (rel z (yr k)).mpr k⟩)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Stack
end
