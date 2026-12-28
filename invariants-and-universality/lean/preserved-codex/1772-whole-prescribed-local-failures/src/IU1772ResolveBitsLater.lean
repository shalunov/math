import IU1772ResolveBitsTrack
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.ResolveBits
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (Q : InternalForcing N)
local notation "Cq" => InternalForcing.carrier Q
local notation "Oq" => InternalForcing.orderCode Q


theorem all_later (W : Space N) (hn : n ∈ N) (o : OrdinalSet n)
    (dn : D ∈ n) (id : i ∈ D) (od : OrdinalSet D) (hd : High D D)
    (idx : Indexed N Cq) (cl : ExactClosed Q n) (tm : T ∈ N) (hm : H ∈ N)
    (shape : Shaped Cq)
    (mono : ∀ p q : Q.Conditions, Q.le p q → ∀ y, Mark q.val y → Mark p.val y)
    (sm : ∀ a f, pair a f ∈ Cq → prod H f ∈ N ∧ SmallIn N n (prod H f))
    (p : Q.Conditions) :
    ∃ q, Q.le q p ∧ ∀ x ∈ H, ∀ y, Mark q.val y → Decided Cq Oq T (pair x y) q.val := by
  have closed : ClosedAt Q n := by
    intro I hi v e r
    obtain ⟨z,l,_⟩ := cl _ hi v e r
    exact ⟨z,l⟩
  obtain ⟨v,enc,le,adv⟩ := run_seq W hn o idx closed dn
    (track_mem W Q tm hm) (all_now W Q hn o idx closed tm shape mono sm) p
  have cmp (i j : El D) : Q.le (v i) (v j) ∨ Q.le (v j) (v i) := by
    rcases od.2.2 _ i.property _ j.property with k|k|k
    · exact .inr (adv i j k).1
    · rw [show i = j from Subtype.ext k]
      exact .inl (Q.refl _)
    exact .inl (adv j i k).1
  obtain ⟨q,l,_,r⟩ := cl D dn v enc cmp
  refine ⟨q,Q.trans (l ⟨_,id⟩) (le ⟨_,id⟩),?_⟩
  intro x xh y k
  obtain ⟨a,m⟩ := (r _).mp k
  obtain ⟨b,bd,ab⟩ := hd _ a.property
  let j : El D := ⟨b,bd⟩
  obtain ⟨u,_,f,_,eq,t⟩ := (rel_pair.mp (adv a j ab).2).2.2
  rw [eq] at m
  exact decided_mono (l j) (t _ xh _ (mark.mp m))
end MixedBV.Ground.Relative.Native.Signed.Fusion.ResolveBits
end
