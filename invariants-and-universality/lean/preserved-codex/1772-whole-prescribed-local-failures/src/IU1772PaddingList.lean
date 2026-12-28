import IU1772PaddingIsometry
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Padding
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


theorem empty_forest (d : LimitBase N r O) : ForestGraph N r r ∅ := by
  have m := empty_mem d.space d.rm
  have em : Simple r ∅ := ⟨fun x h => (notMem_empty x h).elim,
    fun _ _ => ⟨notMem_empty _,fun _ _ => iff_of_false (notMem_empty _) (notMem_empty _)⟩⟩
  refine ⟨⟨⟨em,identity_below d.space d.rm (fun _ k => k)⟩,?_⟩,?_⟩
  · intro x _
    exact ⟨_,m,_,o_lt d,⟨fun _ k => (notMem_empty _ k).elim,
      fun _ _ => iff_of_false (notMem_empty _) (notMem_empty _)⟩,
      identity_below d.space m (fun _ k => (notMem_empty _ k).elim)⟩
  rintro _ _ _ ⟨x,hx,_⟩ _
  exact ⟨_,hx,fun _ _ _ _ h => (notMem_empty _ h).elim⟩

theorem empty_host (d : LimitBase N r O) (kind : Kind) : Host N kind r r ∅ := by
  have e := empty_forest d
  cases kind
  · exact e.1.1
  · exact e.1
  · exact e.1.1
  · exact e.1
  exact e

theorem guest_bound (kind : Kind) (q : Guest N kind r X D) : BoundedGraph N r X D := by
  cases kind
  · exact q
  · exact (show LowGraph N r X D from q).1
  · obtain ⟨a,⟨f,m,k,_⟩,_⟩ := (show BipGuest N r X D from q)
    exact ⟨a,_,m,k⟩
  · exact (show LowGraph N r X D from q).1
  exact (show ForestGraph N r X D from q).1.1

theorem admissible (d : LimitBase N r O) (kind : Kind) (xm : X ∈ N) (dm : D ∈ N)
    (q : Guest N kind r X D) (fm : f ∈ N) (inj : Injects X r f) :
    Host N kind r r (pad X D r f) ∧ Embedding N kind X D r (pad X D r f) f := by
  have s := pad_simple (guest_bound kind q).1 inj
  have b : BoundedGraph N r r (pad X D r f) :=
    ⟨s,identity_below d.space d.rm (fun _ k => k)⟩
  cases kind
  · exact ⟨b,pad_induced (N := N) inj⟩
  · exact ⟨padded_low d xm dm q fm inj,pad_induced (N := N) inj⟩
  · exact ⟨b,degree d.space xm dm d.rm fm inj⟩
  · exact ⟨padded_low d xm dm q fm inj,degree d.space xm dm d.rm fm inj⟩
  obtain ⟨l,a⟩ := (show ForestGraph N r X D from q)
  exact ⟨⟨padded_low d xm dm l fm inj,acyclic d.space xm fm inj a⟩,isometry d xm dm fm inj⟩

theorem list_all (d : LimitBase N r O) (kind : Kind) (py : Pow N (prod r r) Y) :
    ∃ F ∈ N, Covers N kind r Y F := by
  have W := d.space
  obtain ⟨F,fm,k,l⟩ := list_hosts W d.ac d.rm kind py
    ⟨_,(py.2 _).mpr ⟨empty_mem W d.rm,fun _ h => (notMem_empty _ h).elim⟩,empty_host d kind⟩
  refine ⟨_,fm,k,?_⟩
  intro X xm D dm g
  obtain ⟨s,f,m,u⟩ := guest_bound kind g
  have sm := pad_mem W xm dm d.rm m
  have q := pad_simple s u
  have y := (py.2 _).mpr ⟨sm,fun _ z => mem_prod.mpr (q.1 _ z)⟩
  have a := admissible d kind xm dm g m u
  exact ⟨_,y,_,d.rm,_,sm,_,m,l _ y a.1,a.2⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Padding
end
