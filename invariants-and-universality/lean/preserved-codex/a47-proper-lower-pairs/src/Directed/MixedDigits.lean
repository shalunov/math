import Directed.MajorityPredict
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000

/-- At width b+1, flat allows a factor of two about the uniform
probability. The bounds compare integer counts in a common partition. -/
def near (b x y : N M) := stretch y b ≤ x ∧ x < stretch y (S (S b))

def eitherMode (b x y : N M) := x < ev y ∨ near b x y

theorem double_stretch (x : N M) : stretch x 1 = ev x := by
  change stretch x (S 0) = _
  rw [stretch_s,stretch_zero];rfl

theorem near_lower {u v : N M} (a : 1 ≤ b₀) (e : near b₀ u v) :
    ev v ≤ u := by
  rw [←double_stretch]
  exact ll (stretch_later a _) e.1

theorem near_pair_width (e : S 1 ≤ b₀) :
    S (S (S b₀)) ≤ plus b₀ (S b₀) := by
  have q := monoL (S b₀) e
  change plus (S (S 0)) (S b₀) ≤ _ at q
  rwa [sp,sp,zp] at q

theorem middle {u v : N M} (a : S 1 ≤ b₀) (l : ev v ≤ u)
    (h : u < stretch v (S (S (S b₀)))) (q : eitherMode (plus b₀ (S b₀)) u v) :
    False := by
  rcases q with e|e
  · exact nlt l e
  exact nlt (ll (stretch_later (near_pair_width a) _) e.1) h

theorem mixed_left {u v z : N M} (a : S 1 ≤ b₀)
    (l : z ≤ v) (p : near b₀ u v) (q : v < ev z)
    (r : eitherMode (plus b₀ (S b₀)) u z) : False := by
  have h := tll p.2 (stretch_mono _ (le_of_lt q))
  rw [←double_stretch,←stretch_assoc,show plus 1 (S (S b₀)) = S (S (S b₀)) by change plus (S 0) _ = _;rw [sp,zp]] at h
  exact middle a (ll (sum_mono l l) (near_lower (ll (le_of_lt (next _)) a) p)) h r

theorem mixed_right {u v z : N M} (a : S 1 ≤ b₀)
    (l : v ≤ u) (p : u < ev v) (q : near b₀ v z)
    (r : eitherMode (plus b₀ (S b₀)) u z) : False := by
  have h := tll p (sum_mono (le_of_lt q.2) (le_of_lt q.2))
  rw [←stretch_s] at h
  exact middle a (ll (near_lower (ll (le_of_lt (next _)) a) q) l) h r

theorem consistent {u v z : N M} (a : S 1 ≤ b₀)
    (l : v ≤ u) (w : z ≤ v) (p : eitherMode b₀ u v) (q : eitherMode b₀ v z)
    (r : eitherMode (plus b₀ (S b₀)) u z) :
    u < ev v ↔ v < ev z := by
  constructor
  · intro t
    exact q.resolve_right fun e => mixed_right a l t e r
  intro t
  exact p.resolve_right fun e => mixed_left a w e t r

end Predictor

end Directed
