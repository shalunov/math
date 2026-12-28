import IU1772PlanMarksIncoming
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
def Over (T u z : ZFSet.{u}) :=
  Field u fun a b => Field a fun j _ => Field b fun k _ =>
    j ≠ k ∧ pair j z ∈ T ∧ pair k z ∈ T

def shared (T t f : ZFSet.{u}) := pairSep (Over T) (prod f f) t

theorem over_pair :
    Over T (pair (pair j a) (pair k b)) z ↔ j ≠ k ∧ pair j z ∈ T ∧ pair k z ∈ T :=
  field_pair.trans (field_pair.trans field_pair)

section
variable {α : Type (u+1)} {ctx : Env N α} {r u z : α → ZFSet.{u}}
def overTest (W : Space N) (hr : Slot ctx r) (hu : Slot ctx u) (hz : Slot ctx z) :
    Test ctx (fun w => Over (r w) (u w) (z w)) := by
  have tr : Transitive N := fun _ h _ k => W.down h k
  exact fieldTest tr hu (fun w a b => Field a fun j _ => Field b fun k _ =>
    j ≠ k ∧ pair j (z w) ∈ r w ∧ pair k (z w) ∈ r w)
    (fieldTest tr Slot.new.up (fun (w : ZFSet.{u} × ZFSet.{u} × α) j _ =>
      Field w.1 fun k _ => j ≠ k ∧ pair j (z w.2.2) ∈ r w.2.2 ∧ pair k (z w.2.2) ∈ r w.2.2)
      (fieldTest tr Slot.new.up.up (fun (w : ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × α) k _ =>
        w.2.1 ≠ k ∧ pair w.2.1 (z w.2.2.2.2) ∈ r w.2.2.2.2 ∧ pair k (z w.2.2.2.2) ∈ r w.2.2.2.2)
        ((Test.eq Slot.new.up.up.up Slot.new.up).not.and
          ((Test.edge W Slot.new.up.up.up hz.up.up.up.up.up.up hr.up.up.up.up.up.up).and
            (Test.edge W Slot.new.up hz.up.up.up.up.up.up hr.up.up.up.up.up.up)))))
end

theorem overlap_small (W : Space M) (V : Space N) (sub : M ⊆ N) (ns : NoShort M N n)
    (h : Hyp M D L) (idx : Indexed M n) (reg : Regular M n) (it : Indexed M t)
    (hn : Indexed N n) (tm : T ∈ N) (lock : LockedIntersections M n t e T)
    (fm : f ∈ M) (sm : SmallIn M n f) (s : f ⊆ entries e t) :
    collect t (prod f f) (shared T t f) ∈ M ∧
      SmallIn M n (collect t (prod f f) (shared T t f)) := by
  have v := two tm (sub fm)
  have rm : shared T t f ∈ N := relation V (sub (W.prod fm fm)) (sub it.1) v _
    (overTest V (parameter v 0).up.up Slot.new.up Slot.new)
  refine collect_small W V sub ns h idx reg it hn (W.prod fm fm)
    (small_pairs W h idx reg fm sm) rm ?_
  intro a m
  have pm := payload_mem' V (sub it.1) rm (V.down (sub (W.prod fm fm)) m)
  obtain ⟨u,l,w,k,rfl⟩ := mem_prod.mp m
  obtain ⟨j,je,b,_,rfl⟩ := mem_prod.mp (s l)
  obtain ⟨r,re,c,_,rfl⟩ := mem_prod.mp (s k)
  by_cases ne : j ≠ r
  · obtain ⟨X,_,v,e⟩ := lock _ je _ re ne
    refine small_sub V hn.1 (transfer_small sub v) pm ?_
    intro z q
    obtain ⟨zt,k⟩ := payload_iff.mp q
    obtain ⟨_,jl,rl⟩ := over_pair.mp (rel_pair.mp k).2.2
    rw [← e]
    exact mem_inter.mpr ⟨payload_iff.mpr ⟨zt,jl⟩,payload_iff.mpr ⟨zt,rl⟩⟩
  have eq : payload t (shared T t f) (pair (pair j b) (pair r c)) = ∅ := by
    exact (eq_empty _).mpr (fun z u => ne (over_pair.mp (rel_pair.mp (payload_iff.mp u).2).2.2).1)
  rw [eq]
  obtain ⟨j,nj,_⟩ := sm
  exact SmallIn.empty (empty_mem V hn.1) (reg.1.1.sub nj) nj
end MixedBV.Ground.Relative.Native.Signed.Fusion.PlanMarks
end
