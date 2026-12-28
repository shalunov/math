import IU1772HistoriesProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Tuples
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem boxes (W : Space M) (c : Capacity M n t e)
    (cm : C ∈ M) (sm : SmallIn M n C) :
    Below M C t ∧ Below M (prod C t) t := by
  obtain ⟨i,hi,_,b⟩ := sm
  have tm := c.upper.idx.1
  have ot := c.upper.reg.1.1
  have it := ot.1 _ c.lower.nt _ hi
  have u := compose_injections W cm (W.down tm it) tm b
    (identity_below W (W.down tm it) fun _ l => ot.1 _ it _ l)
  exact ⟨u,((show Fits M t C from ⟨cm,u⟩).prod W tm c.upper.sq
    ⟨tm,identity_below W tm fun _ l => l⟩).2⟩

theorem graph_bound (W : Space N) (cm : C ∈ N) (fm : f ∈ N) (fn : IsFunc C t f) :
    Below N f C := by
  let R := pairSep (fun y j => ∃ x ∈ N, y = pair j x) f C
  have v := two fm cm
  have rm : R ∈ N := relation W fm cm v _
    (Test.pairIs W Slot.new.up Slot.new Slot.new.up.up).ex
  refine ⟨_,rm,⟨rel_sub,?_⟩,?_⟩
  · intro y k
    obtain ⟨j,ji,x,_,rfl⟩ := mem_prod.mp (fn.1 k)
    refine ⟨j,rel_pair.mpr ⟨k,ji,x,edge_right W fm k,rfl⟩,?_⟩
    rintro a l
    obtain ⟨_,_,_,_,h⟩ := rel_pair.mp l
    exact (pair_inj.mp h).1.symm
  intro x y j k l
  obtain ⟨xf,ji,a,_,rfl⟩ := rel_pair.mp k
  obtain ⟨yf,_,b,_,rfl⟩ := rel_pair.mp l
  exact congrArg (pair j) ((fn.2 _ ji).unique xf yf)

theorem tuple_bound (W : Space M) (h : Hyp M D L) (dn : D ∈ n) (hi : i ∈ D) (c : Capacity M n t e)
    (cm : C ∈ M) (sm : SmallIn M n C) (seq : Sequences M C t X) :
    Below M X t := by
  have tm := c.upper.idx.1
  have u := (boxes W c cm sm).2
  have z := W.prod cm tm
  have b := short_count W h c.upper.idx c.upper.reg
    (c.upper.reg.1.1.1 _ c.lower.nt _ dn) hi z u
  refine restrict_below W seq.1 (short_mem W tm z) tm ?_ b
  intro f hf
  obtain ⟨fm,fn⟩ := (seq.2 _).mp hf
  obtain ⟨j,k,o,a⟩ := sm
  exact short_iff.mpr ⟨fn.1,fm,j,c.upper.reg.1.1.1 _ c.lower.nt _ k,o,
    compose_injections W fm cm (W.down c.lower.idx.1 k) (graph_bound W cm fm fn) a⟩

theorem tuple_old (W : Space M) (V : Space N) (sub : M ⊆ N) (ns : NoShort M N n)
    (idx : Indexed M n) (on' : OrdinalSet n) (cm : C ∈ M) (sm : SmallIn M n C)
    (tm : t ∈ M) (fm : f ∈ N) (fn : IsFunc C t f) : f ∈ M := by
  obtain ⟨j,k,o,a⟩ := sm
  exact (old_small W V sub ns idx on' (W.prod cm tm) fm fn.1
    ⟨j,k,o,compose_injections V fm (sub cm) (sub (W.down idx.1 k))
      (graph_bound V (sub cm) fm fn) (lift_injection sub a)⟩).1
end MixedBV.Ground.Relative.Native.Signed.Fusion.Tuples
end
