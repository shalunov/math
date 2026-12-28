import IU1772FamiliesReduce
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Families
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def Listing (N : ZFSet.{u}) (k : Kind) (t Y : ZFSet.{u}) :=
  ∃ F ∈ N, Hosts N k t Y F ∧ ∀ D ∈ Y, Host N k t t D → At N F D t D

theorem list_hosts (W : Space N) (ac : Indexing N) (tm : t ∈ N) (k : Kind)
    (py : Pow N (prod t t) Y)
    (ex : ∃ H ∈ Y, Host N k t t H) : Listing N k t Y := by
  let C := prod ({t} : ZFSet.{u}) Y
  have cm := W.prod (singleton_mem W tm) py.1
  let r (D a : ZFSet.{u}) := ∃ H ∈ Y, a = pair t H ∧ Host N k t t H ∧ (Host N k t t D → H = D)
  let v := two tm py.1
  have m : pairSep r Y C ∈ N := relation W py.1 cm v _
    (Test.someIn W (parameter v 1).up.up
      ((Test.pairIs W (parameter v 0).up.up.up Slot.new Slot.new.up).and
        ((Test.Host W k (parameter v 0).up.up.up (parameter v 0).up.up.up Slot.new).and
          ((Test.Host W k (parameter v 0).up.up.up (parameter v 0).up.up.up Slot.new.up.up).imp
            (Test.eq Slot.new Slot.new.up.up)))))
  have all (D) (d : D ∈ Y) : ∃ a ∈ C, r D a := by
    by_cases b : Host N k t t D
    · exact ⟨_,pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,d⟩,D,d,rfl,b,fun _ => rfl⟩
    obtain ⟨H,h,k⟩ := ex
    exact ⟨_,pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,h⟩,H,h,rfl,k,fun z => (b z).elim⟩
  obtain ⟨F,fm,fn,z⟩ := internal_choice W ac py.1 cm m all
  refine ⟨_,fm,⟨⟨C,cm,fn⟩,?_⟩,?_⟩
  · intro D d
    obtain ⟨a,p,_⟩ := fn.2 D d
    obtain ⟨H,y,rfl,b,_⟩ := z D a p
    have hm := W.down py.1 y
    exact ⟨_,tm,_,hm,⟨_,W.pairing tm hm,rfl,p⟩,b⟩
  intro D d b
  obtain ⟨a,p,_⟩ := fn.2 D d
  obtain ⟨H,_,rfl,_,k⟩ := z D a p
  rw [k b] at p
  exact ⟨_,W.pairing tm (W.down py.1 d),rfl,p⟩

theorem all_graphs (W : Space N) (ac : Indexing N) (tm : t ∈ N)
    (py : Pow N (prod t t) Y) : ∃ F ∈ N, Covers N .unrestricted t Y F := by
  have m := empty_mem W tm
  have em : Simple t ∅ := ⟨fun x h => (notMem_empty x h).elim,
    fun _ _ => ⟨notMem_empty _,fun _ _ => iff_of_false (notMem_empty _) (notMem_empty _)⟩⟩
  have b := identity_below W tm (b := t) (fun _ h => h)
  obtain ⟨F,fm,k,l⟩ := list_hosts W ac tm .unrestricted py
    ⟨_,(py.2 _).mpr ⟨m,fun _ h => (notMem_empty _ h).elim⟩,em,b⟩
  refine ⟨_,fm,k,?_⟩
  intro X xm D dm g
  obtain ⟨s,f,m,u⟩ := (show BoundedGraph N t X D from g)
  have sm := pad_mem W xm dm tm m
  have q := pad_simple s u
  have y := (py.2 _).mpr ⟨sm,fun _ z => mem_prod.mpr (q.1 _ z)⟩
  exact ⟨_,y,_,tm,_,sm,_,m,l _ y ⟨q,b⟩,pad_induced (N := N) u⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Families
end
