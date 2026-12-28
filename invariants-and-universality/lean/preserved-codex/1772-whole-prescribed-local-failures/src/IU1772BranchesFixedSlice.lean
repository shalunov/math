import IU1772BranchesFixedStar
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.BranchesFixed
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


def slice (c b : ZFSet.{u}) := prod ({c} : ZFSet.{u}) b

theorem slice_iff : x ∈ slice c b ↔ ∃ j ∈ b, x = pair c j := by
  constructor
  · intro h
    obtain ⟨i,k,j,l,rfl⟩ := mem_prod.mp h
    exact ⟨j,l,by rw [mem_singleton.mp k]⟩
  rintro ⟨j,l,rfl⟩
  exact pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,l⟩

theorem slice_mem (W : Space N) (cm : c ∈ N) (bm : b ∈ N) : slice c b ∈ N :=
  W.prod (singleton_mem W cm) bm

theorem slice_eq (W : Space N) (cm : c ∈ N) (bm : b ∈ N) : EqualSize N (slice c b) b := by
  have v := two cm bm
  refine ⟨_,relation W (slice_mem W cm bm) bm v (fun x j => x = pair c j)
    (Test.pairIs W (parameter v 0).up.up Slot.new Slot.new.up),
    ⟨⟨rel_sub,?_⟩,?_⟩,?_⟩
  · intro x h
    obtain ⟨j,l,e⟩ := slice_iff.mp h
    exact ⟨_,rel_pair.mpr ⟨h,l,e⟩,fun _ u => (pair_inj.mp ((rel_pair.mp u).2.2.symm.trans e)).2⟩
  · exact fun _ _ _ u v => (rel_pair.mp u).2.2.trans (rel_pair.mp v).2.2.symm
  intro j h
  have s := slice_iff.mpr ⟨j,h,(rfl : pair c j = pair c j)⟩
  exact ⟨_,s,rel_pair.mpr ⟨s,h,rfl⟩⟩

theorem enlarged (d : LimitBase N r O) (cm : c ∈ N) (bm : b ∈ N) (ib : Infinite N b)
    (xm : x ∈ N) : EqualSize N (insert x (slice c b)) b := by
  have W := d.space
  have s := slice_mem W cm bm
  have u := insert_mem W xm s
  have h := slice_eq W cm bm
  have j := EqualSize.reverse W s bm h
  obtain ⟨f,m,i,_⟩ := h
  exact bernstein W u bm
    (below_insert W d.om d.digits (d.ac _ bm) (digits_sub d.digits ib) s ⟨_,m,i⟩ xm)
    (compose_injections W bm s u j (identity_below W s (fun _ k => mem_insert_iff.mpr (.inr k))))
end MixedBV.Ground.Relative.Native.Signed.Fusion.BranchesFixed
end
