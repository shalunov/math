import RR.ModelMirror
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

namespace Energy
variable {F H : Real M → N M} {c : Coins m} {Y : Γ → Real M} {r : Rays M}

theorem extend (h : Window i F) (t : i ≤ n) : Window n F :=
  fun x y q => h x y (q.mono t)

theorem act_window (v : Window i F) (t : r.Reaches s k n) (l : i ≤ k) :
    Window n (fun x => F (r.act s x)) := by
  intro x y p
  apply v
  intro z a
  rw [r.rule,r.rule,p _ (t.2 z (tll a l))]

theorem drop_up (c : Coins m) (u : Measured F) (v : Window c.width F)
    (p : Measured H) (q : Window c.width H)
    (i : N M) (h : i < c.width) (b : ∀ x, H (flip i x) = H x) :
    mass c (fun x => times (cond c F (S i) x) (H x)) =
    mass c (fun x => times (cond c F i x) (H x)) := by
  apply dot_eq c (cm _ u _) (extend (cw _ _ _) (Sle.mpr h)) (cm _ u _)
    (extend (cw _ _ _) (le_of_lt h)) p q i b
  intro x
  rw [pair_cond _ u v,cw c F i _ _ (flip_near i x)]

theorem drop_pulled (c : Coins m) (u : Measured F) (v : Window c.width F)
    (p : Measured H) (q : Window c.width H)
    (t : r.Reaches s k c.width) (l : i < k)
    (b : ∀ x, H (flip (r.f s i) x) = H x) :
    mass c (fun x => times (cond c F (S i) (r.act s x)) (H x)) =
    mass c (fun x => times (cond c F i (r.act s x)) (H x)) := by
  have a (j) : Measured (fun x => cond c F j (r.act s x)) :=
    fun x => cm c u _ (r.actD (Num.const _) x)
  apply dot_eq c (a _) (act_window (cw _ _ _) t (Sle.mpr l)) (a _)
    (act_window (cw _ _ _) t (le_of_lt l)) p q _ b
  intro x
  rw [act_flip,pair_cond _ u v,cw c F i _ _ (flip_near i _)]

def cross (c : Coins m) (r : Rays M) (s : N M) (F H : Real M → N M) (i j : N M) :=
  mass c (fun x => times (cond c F i (r.act s x)) (cond c H j x))

theorem drop_left (c : Coins m) (u : Measured F) (v : Window c.width F)
    (p : Measured H) (t : r.Reaches s k c.width) (l : i < k)
    (a : j ≤ c.width) (b : j ≤ r.f s i) :
    cross c r s F H (S i) j = cross c r s F H i j :=
  drop_pulled c u v (cm _ p _) (extend (cw _ _ _) a) t l
    (fun x => cw c H j _ _ ((flip_near (r.f s i) x).mono b))

theorem drop_right (c : Coins m) (u : Measured F)
    (p : Measured H) (q : Window c.width H) (t : r.Reaches s k c.width)
    (a : i ≤ k) (l : j < c.width) (b : i ≤ r.f s j) :
    cross c r s F H i (S j) = cross c r s F H i j := by
  have y (x) : cond c F i (r.act s (flip j x)) = cond c F i (r.act s x) := by
    have z := act_flip r s (r.f s j) x
    rw [r.inv] at z
    rw [z]
    exact cw _ _ _ _ _ ((flip_near (r.f s j) _).mono b)
  have z := drop_up c p q (H:=fun x => cond c F i (r.act s x))
    (fun x => cm _ u _ (r.actD (Num.const _) x))
    (act_window (cw _ _ _) t a) j l y
  unfold cross
  simp only [times_comm (cond c F i _)]
  exact z

/-- Only one exceptional coordinate tag per side can prevent cancellation. -/
theorem orthogonal (c : Coins m) (u : Measured F) (v : Window c.width F)
    (p : Measured H) (q : Window c.width H) (t : r.Reaches s k c.width)
    (l : i < k) (a : j < c.width) (b : s ≠ r.tag i) (d : s ≠ r.tag j) :
    plus (cross c r s F H (S i) (S j)) (cross c r s F H i j) =
    plus (cross c r s F H (S i) j) (cross c r s F H i (S j)) := by
  rcases total (r.f s i) j with z | z
  · have g := trans (tll (r.inc _ _ b) z) (r.inc _ _ d)
    rw [drop_right c u p q t (Sle.mpr l) a (Sle.mpr g),
      drop_right c u p q t (le_of_lt l) a (le_of_lt g)]
  rw [drop_left c u v p t l (Sle.mpr a) (Sle.mpr z),
      drop_left c u v p t l (le_of_lt a) (le_of_lt z),comm]

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
