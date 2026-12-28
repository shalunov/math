import IU1772PlanMarksOld
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.PlanMarks
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
theorem collect_small (W : Space M) (V : Space N) (sub : M ⊆ N) (ns : NoShort M N n)
    (h : Hyp M D L) (idx : Indexed M n) (reg : Regular M n) (it : Indexed M t)
    (hn : Indexed N n) (im : I ∈ M) (sm : SmallIn M n I) (rm : R ∈ N)
    (rows : ∀ i ∈ I, SmallIn N n (payload t R i)) :
    collect t I R ∈ M ∧ SmallIn M n (collect t I R) := by
  obtain ⟨b,bn,_,B,bm,p⟩ := sm
  have a := W.down idx.1 bn
  have v := (two (sub bm) rm).cons (sub im)
  let F := pairSep (fun j y => ∃ i ∈ I, pair i j ∈ B ∧ pair i y ∈ R) b t
  have fm : F ∈ N := relation V (sub a) (sub it.1) v _
    (Test.someIn V (parameter v 0).up.up
      ((Test.edge V Slot.new Slot.new.up.up (parameter v 1).up.up.up).and
        (Test.edge V Slot.new Slot.new.up (parameter v 2).up.up.up)))
  let A (j : El b) := payload t F j.val
  have sb (j : El b) : A j ⊆ t := fun _ k => (payload_iff.mp k).1
  have small (j : El b) : A j ∈ M ∧ SmallIn M n (A j) := by
    by_cases ex : ∃ i ∈ I, pair i j.val ∈ B
    · obtain ⟨i,k,l⟩ := ex
      have s : A j ⊆ payload t R i := by
        intro x y
        obtain ⟨xt,z⟩ := payload_iff.mp y
        obtain ⟨_,_,r,_,u,w⟩ := rel_pair.mp z
        rw [p.2 _ _ _ u l] at w
        exact payload_iff.mpr ⟨xt,w⟩
      have m := payload_mem' V (sub it.1) fm (V.down (sub a) j.property)
      exact old_small W V sub ns idx reg.1.1 it.1 m (sb j)
        (small_sub V hn.1 (rows i k) m s)
    have eq : A j = ∅ := by
      refine (eq_empty _).mpr ?_
      intro x y
      obtain ⟨_,_,r,m,u,_⟩ := rel_pair.mp (payload_iff.mp y).2
      exact ex ⟨_,m,u⟩
    rw [eq]
    exact ⟨empty_mem W a,SmallIn.empty (empty_mem W a) (reg.1.1.sub bn) bn⟩
  obtain ⟨X,x⟩ := W.power it.1
  have r := two (sub it.1) fm
  let H := pairSep (fun j y => y = payload t F j) b X
  have hm : H ∈ N := relation V (sub a) (sub x.1) r _ (payloadTest V
    (parameter r 0).up.up (parameter r 1).up.up Slot.new.up Slot.new)
  have enc : Encoded N A := by
    refine ⟨H,hm,?_⟩
    intro j y
    exact ⟨fun k => (rel_pair.mp k).2.2,fun e => e.symm ▸ rel_pair.mpr
      ⟨j.property,(x.2 _).mpr ⟨(small j).1,sb j⟩,rfl⟩⟩
  have back := coded_back V sub ns idx.1 bn x.1 enc (fun j => (x.2 _).mpr ⟨(small j).1,sb j⟩)
  obtain ⟨Y,m,k⟩ := Encoded.merge W a it.1 back sb
  have l := Merged.small W a it (fun u r => regular_sum W h idx reg u r bn) back sb
    (fun j => (small j).2) k
  have eq : Y = collect t I R := by
    apply ZFSet.ext
    intro y
    rw [k,collect_iff]
    constructor
    · rintro ⟨j,v⟩
      obtain ⟨yt,r⟩ := payload_iff.mp v
      obtain ⟨_,_,i,u,_,z⟩ := rel_pair.mp r
      exact ⟨yt,i,u,z⟩
    rintro ⟨yt,i,u,z⟩
    obtain ⟨j,r,_⟩ := p.1.2 _ u
    have jb := (pair_mem_prod.mp (p.1.1 r)).2
    exact ⟨⟨_,jb⟩,payload_iff.mpr ⟨yt,rel_pair.mpr ⟨jb,yt,i,u,r,z⟩⟩⟩
  exact eq ▸ And.intro m l
end MixedBV.Ground.Relative.Native.Signed.Fusion.PlanMarks
end
