import IU1772PrescribedDisplay
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Prescribed
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries Fusion.Canopy Fusion.Filtration Fusion.Badges Fusion.Address Fusion.Crossings Fusion.Keys Fusion.Trimming Fusion.Crowns Fusion.Summits
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}

variable {G G₀ G₁ σ₀ σ₁ τ₀ τ₁ β₀ β₁ : ZFSet.{u}}
variable {o o₁ o₂ l₁ l₂ m₁ m₂ : ZFSet.{u}}

theorem generic_through (Q : InternalForcing M) [Countable ↥M] (p : Q.Conditions) :
    ∃ G : Set Q.Conditions, Generic Q G ∧ p ∈ G := by
  classical
  let : Nonempty ↥M := ⟨⟨Q.carrier,Q.carrier_mem⟩⟩
  obtain ⟨a,onto⟩ := exists_surjective_nat ↥M
  let dense (D : ZFSet.{u}) := ∀ x : Q.Conditions, ∃ y : Q.Conditions, Q.le y x ∧ y.val ∈ D
  have step (n : ℕ) (x : Q.Conditions) :
      ∃ y : Q.Conditions, Q.le y x ∧ (dense (a n).val → y.val ∈ (a n).val) := by
    by_cases d : dense (a n).val
    · obtain ⟨y,h,k⟩ := d x
      exact ⟨_,h,fun _ => k⟩
    exact ⟨x,Q.refl x,fun d' => (d d').elim⟩
  let f : ℕ → Q.Conditions := Nat.rec p (fun n x => (step n x).choose)
  have dec (i j : ℕ) (le : i ≤ j) : Q.le (f j) (f i) := by
    induction le with
    | refl => exact Q.refl _
    | @step j _ ih => exact Q.trans (step j (f j)).choose_spec.1 ih
  let G := {x : Q.Conditions | ∃ n, Q.le (f n) x}
  have inc (n : ℕ) : f n ∈ G := ⟨_,Q.refl (f n)⟩
  refine ⟨G,⟨⟨_,inc 0⟩,?_,?_,?_⟩,inc 0⟩
  · rintro x y ⟨i,h⟩ ⟨j,k⟩
    exact ⟨_,inc (max i j),Q.trans (dec _ _ (Nat.le_max_left i j)) h,
      Q.trans (dec _ _ (Nat.le_max_right i j)) k⟩
  · rintro x y ⟨i,h⟩ k
    exact ⟨i,Q.trans h k⟩
  · intro D dm _ d
    obtain ⟨i,hi⟩ := onto ⟨D,dm⟩
    have eq : (a i).val = D := congrArg Subtype.val hi
    rw [← eq] at d ⊢
    exact ⟨_,inc (i+1),(step i (f i)).choose_spec.2 d⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Prescribed
end
