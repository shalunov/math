import MartinLR.Coarse
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Signed
open Classical Computes
open FirstJump.Coding.Internal (v vd vD vdD Clock pos limit_local agree_limit clock)
open FirstJump.Majorants.Internal
open FirstJump.Internal.Shifted (tables join_window)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open MartinLR.Distribution Hyp
universe u
variable {M : Model.{u}} {x y z r s t m P E : Real M} {a b d e i j n q g w k l p : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z : Γ → Real M} {I J K : Γ → N M}
variable {f : Fn M} {K₀ : Real M} {v₀ : Full K₀} {J₀ : Weighted.Catalog x}
variable {F : Real M → M.obj} {β Δ u : Real M → Real M}
set_option maxHeartbeats 3100000
set_option maxRecDepth 5100
open Weighted (Process Ordering outcome leafOrder projected scaledHist)
variable {A B : N M} {c : Coins A} {b₀ : Coins B} {G : Real M → N M} {H : Process M}
open Weighted (aligned keyAt)
open Rounding (distance distance_symm to_distance)

theorem align_up (c : Coins A) (h : J₀.precision (keyAt n l r) ≤ p)
    (u : g < J₀.count n) (m : Real M) :
    aligned J₀ m n (plus p c.width) l r g = times A (aligned J₀ m n p l r g) := by
  obtain ⟨j,v⟩ := apart h
  unfold aligned Weighted.alignAt
  dsimp only
  rw [Weighted.rebase_read _ _ u,Weighted.rebase_read _ _ u,v,add_assoc,Exit.cut_plus,
    Exit.cut_plus,Weighted.denom c]

theorem align_tolerance (c : Coins A) (b₀ : Coins B)
    (w : ev (eight k) ≤ pow d) (v : N M) :
    ev (eight (sigma k (fun _ => times A (stretch B v)))) ≤
      pow (plus (plus (plus d v) b₀.width) c.width) := by
  have z := error_charge b₀ w
  rw [Weighted.times_size] at z
  have h := left_mono A (stretch_mono v z)
  rw [←stretch_assoc,←Weighted.times_size b₀] at h
  have E (k : N M) : pow (plus k c.width) = times A (pow k) := (Weighted.denom c 1 k).symm
  rw [E, sigma_times A (inside_const (stretch B v)),Weighted.sigma_scale v (inside_const B)]
  unfold eight ev at h ⊢
  simpa only [stretch_add,times_add] using h

theorem fine_dist {a₁ a₂ : N M} (b₀ : Coins B)
    (h : stretch (distance a₁ a₂) d ≤ pow (plus (plus d w) b₀.width)) :
    a₁ ≤ plus a₂ (stretch B w) ∧ a₂ ≤ plus a₁ (stretch B w) := by
  rw [Weighted.times_size b₀,comm d w,stretch_assoc] at h
  have v := cancel_stretch h
  constructor
  · exact ll (to_distance _ _) (sum_mono (refl _) v)
  rw [distance_symm] at v
  exact ll (to_distance _ _) (sum_mono (refl _) v)

/-- Numeric closeness on one public cylinder. The interior grid,
the public cylinder length and the terminal width are independent. -/
def Close (J : Weighted.Catalog x) (m : Real M) (n l : N M) (r : Real M)
    (b₀ : Coins B) (H : Process M) (d w : N M) :=
  let p := plus (plus d w) b₀.width
  J.precision (keyAt n l r) ≤ p ∧
  ∀ g, g < J.count n →
    (aligned J m n p l r g ≠ 0 → Ordering n g) ∧
      stretch (distance (projected b₀ H l r g) (aligned J m n p l r g)) d ≤ pow p

theorem coarse_approx (a : Weighted.Terminal b₀ H n (J₀.count n) (plus d w))
    (p : ev (eight (J₀.count n)) ≤ pow d) (v : l ≤ c.width)
    (z : Close J₀ m n l r b₀ H d w) {U : Process M}
    (h : ∀ g, g < J₀.count n →
      scaledHist c (Reading.leftIn P c.width) (U n) l r (plus (plus d w) b₀.width) g ≤
      plus (projected c (coarsen b₀ H c.width) l r g) (times A B)) (t : N M) :
    Weighted.Approx P J₀ m U (coarsen b₀ H c.width) c t n
      (plus (plus d w) b₀.width) l r (fun _ => times A (stretch B w)) := by
  refine ⟨inside_const _,ll z.1 (leP _ _),?_,?_,?_,?_,align_tolerance c b₀ p w⟩
  · intro g u h₀
    apply (z.2 g u).1
    intro e
    apply h₀
    rw [align_up c z.1 u,e,times_zero]
  · intro g u
    rw [coarse_project a u v,align_up c z.1 u,←times_add]
    exact left_mono _ (fine_dist b₀ (z.2 g u).2).1
  · intro g u
    rw [coarse_project a u v,align_up c z.1 u,←times_add]
    exact left_mono _ (fine_dist b₀ (z.2 g u).2).2
  intro _ g u
  exact ll (h g u) (sum_mono (refl _) (left_mono _ (Reading.stretch_ge _ _)))

end MartinLR.Signed
