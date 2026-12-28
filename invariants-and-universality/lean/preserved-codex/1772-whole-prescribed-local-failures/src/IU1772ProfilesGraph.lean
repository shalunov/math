import IU1772ProfilesEquals
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Profiles
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem first_size (W : Space M) (h : Hyp M D L) (c : Capacity M n t e)
    (dt : D ∈ t) (hi : i ∈ D) (hy : Pow M (prod t t) Y) :
    Fits M t (first M n t Y) := by
  have it := c.upper.idx
  have tm := c.lower.tm
  have sq := c.upper.sq
  have v : Fits M t (Short M t t) := ⟨short_mem W tm tm,
    short_count W h it c.upper.reg dt hi tm (identity_below W tm (fun _ k => k))⟩
  have w : Fits M t (Short M t (prod t t)) := ⟨short_mem W tm (W.prod tm tm),
    short_count W h it c.upper.reg dt hi (W.prod tm tm) sq⟩
  refine (v.prod W tm sq w).sub W tm (first_mem W c.lower.idx.1 tm hy) ?_
  intro z m
  obtain ⟨a,_,f,_,rfl,_⟩ := mem_pairSep.mp m
  obtain ⟨s,am,⟨j,jn,p⟩,fm,g⟩ := (first_iff hy).mp m
  have b : SmallIn M t a := ⟨j,c.lower.rt.1.1.1 _ c.lower.nt _ jn,p⟩
  have tier : Tier M t t t a f := by
    refine ⟨s,?_,b,?_⟩
    · intro x m
      obtain ⟨u,i,v,k,rfl⟩ := mem_prod.mp (g.1 m)
      exact pair_mem_prod.mpr ⟨i,s k⟩
    intro x l
    have y := payload_mem' W tm fm (W.down tm l)
    exact ⟨y,small_sub W tm b y (fun _ m => (pair_mem_prod.mp (g.1 (payload_iff.mp m).2)).2)⟩
  have sm := lower_size W h it c.upper.reg it it am fm tier
  refine pair_mem_prod.mpr ⟨short_iff.mpr ⟨s,am,b⟩,short_iff.mpr ⟨?_,fm,sm⟩⟩
  intro x m
  obtain ⟨u,i,v,k,rfl⟩ := mem_prod.mp (g.1 m)
  exact pair_mem_prod.mpr ⟨s i,s k⟩

theorem domain_size (W : Space M) (h : Hyp M D L) (c : Capacity M n t e)
    (ix : Indexed M U) (m : f ∈ M) (s : f ⊆ prod e U) (b : SmallIn M t f) :
    domainOf e U f ∈ M ∧ SmallIn M t (domainOf e U f) := by
  have em := c.upper.tm
  have v := two ix.1 m
  have am : domainOf e U f ∈ M := sep_mem W em v _
    (Test.someIn W (parameter v 0) (Test.edge W input.up Slot.new (parameter v 1).up))
  have idx := Indexed.sub W (Indexed.product W h (c.index W) ix) m s
  let R := pairSep (fun x p => ∃ y ∈ U, p = pair x y) (domainOf e U f) f
  have rm : R ∈ M := relation W am m v _
    (Test.someIn W (parameter v 0).up.up (Test.pairIs W Slot.new.up.up Slot.new Slot.new.up))
  have l := thin_relation W am idx rm (by
    intro x k
    obtain ⟨_,y,j,r⟩ := mem_sep.mp k
    exact ⟨_,r,rel_pair.mpr ⟨k,r,_,j,rfl⟩⟩) (by
    intro x y z p q
    obtain ⟨_,_,_,_,l⟩ := rel_pair.mp p
    obtain ⟨_,_,_,_,r⟩ := rel_pair.mp q
    exact (pair_inj.mp (l.symm.trans r)).1)
  exact ⟨am,along W c.lower.tm am m l b⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Profiles
end
