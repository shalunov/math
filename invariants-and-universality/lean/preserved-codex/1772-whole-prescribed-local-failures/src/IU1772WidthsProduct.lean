import IU1772WidthsEdges
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Widths
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


theorem low_host (d : LimitBase N r O) (cr : C ∈ r) (py : Pow N (prod r r) Y)
    (fm : F ∈ N) (fn : IsFunc C r F) :
    labels N r C Y ∈ N ∧ edges r F (labels N r C Y) ∈ N ∧
    LowGraph N r (labels N r C Y) (edges r F (labels N r C Y)) := by
  have W := d.space
  have cm := W.down d.rm cr
  have lm := labels_mem W d.rm cm py.1
  have o := d.sing.1.1.1
  refine ⟨lm,edges_mem W d.rm fm lm,⟨edges_simple,labels_size d cr py⟩,?_⟩
  intro x xh
  let U := labels N r C Y
  let H := edges r F U
  let B := payload U H x
  have bm : B ∈ N := payload_mem' W lm (edges_mem W d.rm fm lm) (W.down lm xh)
  have s : B ⊆ U := fun _ k => (payload_iff.mp k).1
  have sz : SmallIn N r B := by
    obtain ⟨a,_,p,_,c,ck,h,_,_,ex⟩ := (labels_iff W d.rm o cm py).mp xh
    obtain ⟨m,mf,mq⟩ := fn.2 c ck
    have mr := (pair_mem_prod.mp (fn.1 mf)).2
    refine bounded_labels d cr py mr bm s ?_
    intro y yh j v
    obtain ⟨b,_,q,_,k,_,l,_,_,ey⟩ := (labels_iff W d.rm o cm py).mp (s yh)
    have u := (rel_pair.mp (payload_iff.mp yh).2).2.2.2.1
    rw [ex,ey] at u
    rw [ey] at v
    obtain ⟨z,_,zh,bz⟩ := allows_pack.mp u
    rw [← layer_pack.mp v,← mq z zh]
    exact bz
  obtain ⟨b,br,_,w⟩ := sz
  exact ⟨B,bm,b,br,⟨fun _ k => s k,fun _ k =>
    ⟨fun h => (payload_iff.mp h).2,fun h => payload_iff.mpr ⟨k,h⟩⟩⟩,w⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Widths
end
