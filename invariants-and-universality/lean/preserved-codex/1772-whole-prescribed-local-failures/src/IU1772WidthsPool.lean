import IU1772WidthsSmall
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

def pool (r C Y : ZFSet.{u}) := prod (prod r (prod r r)) (prod C Y)
def labels (N r C Y : ZFSet.{u}) :=
  ZFSet.sep (fun x => ReadRows N x fun a p _ h => p ∈ prod a a ∧ Sub h (prod a a)) (pool r C Y)
def Layer (x a : ZFSet.{u}) := Field x fun p _ => Field p fun b _ => b = a

theorem layer_pack : Layer (pack a p c h) i ↔ a = i := field_pair.trans field_pair

def layerTest {α : Type (u+1)} {ctx : Env N α} {f' g' : α → ZFSet.{u}}
    (W : Space N) (x : Slot ctx f') (i : Slot ctx g') :
    Test ctx (fun v => Layer (f' v) (g' v)) := by
  have tr : Transitive N := fun _ k _ w => W.down k w
  exact fieldTest tr x (fun v p _ => Field p fun b _ => b = g' v)
    (fieldTest tr Slot.new.up (fun (v : ZFSet.{u} × ZFSet.{u} × α) b _ => b = g' v.2.2)
      (Test.eq Slot.new.up i.up.up.up.up))

theorem pool_mem (W : Space N) (rm : r ∈ N) (cm : C ∈ N) (ym : Y ∈ N) :
    pool r C Y ∈ N := W.prod (W.prod rm (W.prod rm rm)) (W.prod cm ym)

theorem labels_mem (W : Space N) (rm : r ∈ N) (cm : C ∈ N) (ym : Y ∈ N) :
    labels N r C Y ∈ N := by
  exact sep_mem W (pool_mem W rm cm ym) (two rm cm) _
    (rowsTest W input (fun _ a p _ h => p ∈ prod a a ∧ Sub h (prod a a))
      ((Test.prod W Slot.new.up.up.up Slot.new.up.up.up Slot.new.up.up).and
        (Test.every W Slot.new (Test.prod W Slot.new.up.up.up.up Slot.new.up.up.up.up Slot.new))))

theorem labels_iff (W : Space N) (rm : r ∈ N) (o : OrdinalSet r) (cm : C ∈ N)
    (py : Pow N (prod r r) Y) :
    x ∈ labels N r C Y ↔ ∃ a ∈ r, ∃ p ∈ prod a a, ∃ c ∈ C, ∃ h ∈ N,
      h ⊆ prod a a ∧ x = pack a p c h := by
  constructor
  · intro l
    obtain ⟨m,_,_,_,_,_,_,_,hm,rfl,p,k⟩ := mem_sep.mp l
    obtain ⟨b,v⟩ := pair_mem_prod.mp m
    exact ⟨_,(pair_mem_prod.mp b).1,_,p,_,(pair_mem_prod.mp v).1,_,hm,fun _ u => k _ u,rfl⟩
  rintro ⟨a,l,p,w,c,k,h,m,s,rfl⟩
  have inc : prod a a ⊆ prod r r := by
    intro z u
    obtain ⟨i,b,j,d,rfl⟩ := mem_prod.mp u
    exact pair_mem_prod.mpr ⟨o.1 _ l _ b,o.1 _ l _ d⟩
  have hy := (py.2 _).mpr ⟨m,fun _ u => inc (s u)⟩
  exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨l,inc w⟩,pair_mem_prod.mpr ⟨k,hy⟩⟩,
    rows_iff.mpr ⟨W.down rm l,W.down (W.prod rm rm) (inc w),W.down cm k,m,w,fun _ v => s v⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Widths
end
