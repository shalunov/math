import IU1772ShadeProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.WalkMarks
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def Sorted (I S F : ZFSet.{u}) :=
  IsFunc I S F ∧ (∀ x ∈ S, ∃ j ∈ I, pair j x ∈ F) ∧
    ∀ j ∈ I, ∀ k ∈ j, ∀ x y, pair k x ∈ F → pair j y ∈ F → x ∈ y

theorem sort_short (W : Space M) (hn : n ∈ M) (init : Initial M n)
    (ot : OrdinalSet t) (hs : S ∈ Short M n t) :
    ∃ I ∈ n, ∃ F ∈ M, Sorted I S F := by
  obtain ⟨su,sm,sh⟩ := short_iff.mp hs
  obtain ⟨Y,hy⟩ := W.power (W.prod hn sm)
  let f := ranks n S Y
  have fm : f ∈ M := ranks_mem W hn sm hy.1
  have fs : f ⊆ prod n S := rel_sub
  have o := init.1
  have good : CorrectBefore S f n := ranks_correct o ((hy.2 _).mpr ⟨fm,fs⟩)
  have unique {j x y} (p : pair j x ∈ f) (q : pair j y ∈ f) : x = y := by
    obtain ⟨jn,xs⟩ := pair_mem_prod.mp (fs p)
    have ys := (pair_mem_prod.mp (fs q)).2
    have a := (good _ jn _ xs).mp p
    have b := (good _ jn _ ys).mp q
    rcases ot.2.2 _ (su xs) _ (su ys) with k|k|k
    · exact (b.2 _ k xs a.1).elim
    · exact k
    exact (a.2 _ k ys b.1).elim
  have missing : ∃ i ∈ n, ¬ ∃ x, pair i x ∈ f := by
    by_contra! h
    have inj : Injects n S f := by
      refine ⟨⟨fs,?_⟩,?_⟩
      · intro j jn
        obtain ⟨x,p⟩ := h j jn
        exact ⟨x,p,fun _ q => unique q p⟩
      intro i j x p q
      obtain ⟨hi,xs⟩ := pair_mem_prod.mp (fs p)
      have hj := (pair_mem_prod.mp (fs q)).1
      rcases o.2.2 _ hi _ hj with l|l|l
      · exact (mem_irrefl _ (((good _ hj _ xs).mp q).1 _ l _ xs p)).elim
      · exact l
      exact (mem_irrefl _ (((good _ hi _ xs).mp p).1 _ l _ xs q)).elim
    obtain ⟨k,kn,_,b⟩ := sh
    exact init.2 _ kn (compose_injections W hn sm (W.down hn kn) ⟨f,fm,inj⟩ b)
  obtain ⟨I,⟨in',no,prev⟩,_⟩ := o.least (d := fun i => ¬ ∃ x, pair i x ∈ f) missing
  have past {i x} (l : i ∈ n) (xs : x ∈ S) (u : ¬ AboveEarlier S f i x) :
      ∃ j ∈ i, pair j x ∈ f := by
    unfold AboveEarlier at u
    push Not at u
    obtain ⟨j,⟨h,⟨y,ys,p,b⟩,a⟩,_⟩ := (o.sub l).least
      (d := fun j => ∃ y ∈ S, pair j y ∈ f ∧ y ∉ x) u
    have g := (good _ (o.1 _ l _ h) _ ys).mp p
    rcases ot.2.2 _ (su ys) _ (su xs) with k|k|k
    · exact (b k).elim
    · exact ⟨j,h,k ▸ p⟩
    exact (g.2 _ k xs (fun m w z v r => Classical.byContradiction
      (fun neg => a m w ⟨z,v,r,neg⟩))).elim
  have bad (x) (xs : x ∈ S) : ¬ AboveEarlier S f I x := by
    intro a
    obtain ⟨y,⟨_,⟨ys,up⟩,b⟩,_⟩ := ot.least (d := fun z => z ∈ S ∧ AboveEarlier S f I z)
      ⟨x,su xs,xs,a⟩
    exact no ⟨y,(good _ in' _ ys).mpr ⟨up,fun z l v w => b z l ⟨v,w⟩⟩⟩
  refine ⟨I,in',part I S f,inter_mem W fm (W.prod (W.down hn in') sm),
    ⟨fun _ k => (mem_inter.mp k).2,?_⟩,?_,?_⟩
  · intro j l
    obtain ⟨x,p⟩ := Classical.byContradiction (prev j l)
    exact ⟨x,part_pair.mpr ⟨p,l,(pair_mem_prod.mp (fs p)).2⟩,
      fun _ q => unique (part_pair.mp q).1 p⟩
  · intro x xs
    obtain ⟨j,h,p⟩ := past in' xs (bad x xs)
    exact ⟨j,h,part_pair.mpr ⟨p,h,xs⟩⟩
  intro j h k l x y p q
  obtain ⟨r,_,xs⟩ := part_pair.mp p
  obtain ⟨v,_,ys⟩ := part_pair.mp q
  exact ((good _ (o.1 _ in' _ h) _ ys).mp v).1 _ l _ xs r
end MixedBV.Ground.Relative.Native.Signed.Fusion.WalkMarks
end
