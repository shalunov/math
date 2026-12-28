import IU1772WidthsPool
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

variable (d : LimitBase N r O)
include d

theorem pool_small (ar : a ∈ r) (cr : C ∈ r) (py : Pow N (prod a a) Y) :
    SmallIn N r (pool a C Y) := by
  have W := d.space
  have am := W.down d.rm ar
  have cm := W.down d.rm cr
  have v := W.prod am am
  have s := narrow_square d ar
  have z := narrow_product d am v (small_ordinal d ar) s
  have k := narrow_product d cm py.1 (small_ordinal d cr) (narrow_power d v s py)
  exact narrow_product d (W.prod am v) (W.prod cm py.1) z k

theorem bounded_labels (cr : C ∈ r) (py : Pow N (prod r r) Y) (ar : a ∈ r)
    (xm : X ∈ N) (l : X ⊆ labels N r C Y)
    (b : ∀ x ∈ X, ∀ j, Layer x j → j ∈ a) : SmallIn N r X := by
  have W := d.space
  have am := W.down d.rm ar
  have o := d.sing.1.1.1
  obtain ⟨Z,p⟩ := W.power (W.prod am am)
  refine small_sub W d.rm (pool_small d ar cr p) xm ?_
  intro x k
  obtain ⟨i,_,u,h,c,m,y,ym,s,rfl⟩ :=
    (labels_iff W d.rm o (W.down d.rm cr) py).mp (l k)
  have z := b _ k _ (layer_pack.mpr rfl)
  have inc : prod i i ⊆ prod a a := by
    intro w q
    obtain ⟨j,f,t,v,rfl⟩ := mem_prod.mp q
    exact pair_mem_prod.mpr ⟨o.2.1 _ ar _ z _ f,o.2.1 _ ar _ z _ v⟩
  exact pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨z,inc h⟩,
    pair_mem_prod.mpr ⟨m,(p.2 _).mpr ⟨ym,fun _ f => inc (s f)⟩⟩⟩

theorem labels_size (cr : C ∈ r) (py : Pow N (prod r r) Y) :
    Below N (labels N r C Y) r := by
  have W := d.space
  have cm := W.down d.rm cr
  let U := labels N r C Y
  have um := labels_mem W d.rm cm py.1
  let R := pairSep (fun a x => Layer x a) r U
  have m : R ∈ N := relation W d.rm um (two d.rm cm) _ (layerTest W Slot.new Slot.new.up)
  have l (a) (ar : a ∈ r) : Below N (payload U R a) r := by
    have p := payload_mem' W um m (W.down d.rm ar)
    obtain ⟨b,k,z⟩ := high d _ ar
    refine at_most d p (bounded_labels d cr py k p (fun _ w => (payload_iff.mp w).1) ?_)
    intro x hx j u
    obtain ⟨i,_,_,_,_,_,_,_,_,rfl⟩ :=
      (labels_iff W d.rm d.sing.1.1.1 cm py).mp (payload_iff.mp hx).1
    rw [← layer_pack.mp u,layer_pack.mp (rel_pair.mp (payload_iff.mp hx).2).2.2]
    exact z
  have b := Regions.combine W d.ac d.rm d.square d.rm (identity_below W d.rm fun _ h => h) um m l
  refine restrict_below W um (collect_mem W um d.rm m) d.rm ?_ b
  intro x h
  obtain ⟨i,k,_,_,_,_,_,_,_,rfl⟩ := (labels_iff W d.rm d.sing.1.1.1 cm py).mp h
  exact collect_iff.mpr ⟨h,i,k,rel_pair.mpr ⟨k,h,layer_pack.mpr rfl⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Widths
end
