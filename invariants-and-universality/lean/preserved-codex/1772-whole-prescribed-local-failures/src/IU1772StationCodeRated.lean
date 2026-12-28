import IU1772BranchesNames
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
variable {α : Type (u+1)} {ctx : Env N α} {o g a b c d e j i p q r k f : α → ZFSet.{u}}
def ratedFilter (W : Space N) (r₀ : labels ctx)
    (so : Slot ctx o) (sg : Slot ctx g) (sa : Slot ctx a) (sb : Slot ctx b) (sc : Slot ctx c) (sd : Slot ctx d) (se : Slot ctx e) (sj : Slot ctx j) (si : Slot ctx i) (sp : Slot ctx p) (sq : Slot ctx q) (sr : Slot ctx r) (sk : Slot ctx k) (sf : Slot ctx f) :
    Test ctx (fun v => Rated N (o v) (g v) (a v) (b v) (c v) (insert (q v) (d v)) (e v) (j v) (i v) (p v) (q v) (r v) (k v) (f v)) := by
  apply ((Ceiling.taggedTest W sq.up sd.up Slot.new).and
    (ratedTest W r₀.up so.up sg.up sa.up sb.up sc.up Slot.new se.up sj.up si.up sp.up sq.up sr.up sk.up sf.up)).ex.iff_of
  intro v l
  exact ⟨fun ⟨_,_,u,w⟩ => Ceiling.tag_iff.mp u ▸ w,fun m =>
    ⟨_,insert_mem W (sq.inside l) (sd.inside l),Ceiling.tag_iff.mpr rfl,m⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.StationCode
end
