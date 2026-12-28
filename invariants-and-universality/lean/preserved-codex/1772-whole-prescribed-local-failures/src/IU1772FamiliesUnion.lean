import IU1772FamiliesSelect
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

def stack (I t R Y : ZFSet.{u}) :=
  pairSep (fun a b => Field a fun i x => Field b fun j y =>
    i = j ∧ ∃ H ∈ Y, pair i H ∈ R ∧ pair x y ∈ H) (prod I t) (prod I t)

theorem stack_mem (W : Space N) (im : I ∈ N) (tm : t ∈ N) (rm : R ∈ N) (ym : Y ∈ N) :
    stack I t R Y ∈ N := by
  have tr : Transitive N := fun _ k _ w => W.down k w
  let v := two rm ym
  let φ (i x j y : ZFSet.{u}) := i = j ∧ ∃ H ∈ Y, pair i H ∈ R ∧ pair x y ∈ H
  exact relation W (W.prod im tm) (W.prod im tm) v _
    (fieldTest tr Slot.new.up (fun a i x => Field a.1 (φ i x))
      (fieldTest tr Slot.new.up.up (fun a => φ a.2.1 a.1)
        ((Test.eq Slot.new.up.up.up Slot.new.up).and
          (Test.someIn W (parameter v 1).up.up.up.up.up.up
            ((Test.edge W Slot.new.up.up.up.up Slot.new (parameter v 0).up.up.up.up.up.up.up).and
              (Test.edge W Slot.new.up.up.up Slot.new.up Slot.new))))))

theorem stack_pair : pair (pair i x) (pair j y) ∈ stack I t R Y ↔
    (i ∈ I ∧ x ∈ t) ∧ (j ∈ I ∧ y ∈ t) ∧ i = j ∧ ∃ H ∈ Y, pair i H ∈ R ∧ pair x y ∈ H := by
  simp only [stack,rel_pair,pair_mem_prod,field_pair]

theorem stack_simple (p : ∀ i y, pair i y ∈ R → Pads N F t i y) :
    Simple (prod I t) (stack I t R Y) := by
  have flip (i x j y) (a : pair (pair i x) (pair j y) ∈ stack I t R Y) :
      pair (pair j y) (pair i x) ∈ stack I t R Y := by
    obtain ⟨u,v,rfl,H,hy,h,k⟩ := stack_pair.mp a
    exact stack_pair.mpr ⟨v,u,rfl,H,hy,h,(((p i H h).1.2 _ u.2).2 _ v.2).mp k⟩
  refine ⟨fun _ h => mem_prod.mp (rel_sub h),?_⟩
  intro a ha
  obtain ⟨i,_,x,hx,rfl⟩ := mem_prod.mp ha
  constructor
  · intro l
    obtain ⟨_,_,_,H,_,k,m⟩ := stack_pair.mp l
    exact ((p i H k).1.2 _ hx).1 m
  intro b hb
  obtain ⟨j,_,y,_,rfl⟩ := mem_prod.mp hb
  exact ⟨flip _ _ _ _,flip _ _ _ _⟩

theorem copy_in (W : Space N) (tm : t ∈ N) (im : I ∈ N) (fn : IsFunc I Y R)
    (hi : i ∈ I) (h : pair i H ∈ R) :
    ∃ f ∈ N, Relative.Induced N t H (prod I t) (stack I t R Y) f := by
  let v := two (W.down im hi) tm
  have m := relation W tm (W.prod im tm) v (fun x a => a = pair i x)
    (Test.pairIs W (parameter v 0).up.up Slot.new.up Slot.new)
  refine ⟨_,m,⟨⟨rel_sub,?_⟩,?_⟩,?_⟩
  · intro x hx
    exact ⟨_,rel_pair.mpr ⟨hx,pair_mem_prod.mpr ⟨hi,hx⟩,rfl⟩,fun _ l => (rel_pair.mp l).2.2⟩
  · intro x y a k l
    exact (pair_inj.mp ((rel_pair.mp k).2.2.symm.trans (rel_pair.mp l).2.2)).2
  intro x hx y hy a _ b _ k l
  rw [(rel_pair.mp k).2.2,(rel_pair.mp l).2.2,stack_pair]
  refine ⟨fun e => ⟨⟨hi,hx⟩,⟨hi,hy⟩,rfl,H,(pair_mem_prod.mp (fn.1 h)).2,h,e⟩,?_⟩
  rintro ⟨_,_,_,_,_,v,w⟩
  exact single_value fn v h ▸ w
end MixedBV.Ground.Relative.Native.Signed.Fusion.Families
end
