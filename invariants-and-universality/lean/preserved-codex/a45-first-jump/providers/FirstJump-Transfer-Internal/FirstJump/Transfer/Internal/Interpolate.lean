import FirstJump.Transfer.Internal.Affine

/-! Order, slope, and independence of the segment representation for arbitrary rational parameters. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal.Cubical
noncomputable section
namespace FirstJump.Transfer.Internal
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {a b f x : Fn M} {z r y U V : Real M} {i j k m n w : N M}

open RR.Internal.Rounding
variable {p q d e t : N M}

theorem nodes (u : Computes f a) (v : Computes f b) (h : Name z a)
    (l : i ≤ j) (s : j ≤ n) (k q : N M) :
    asc (node (clock a b k) n i q) (node a n i q)
      (node (clock a b k) n j q) (node a n j q) :=
  asc.mult ⟨refine_le u.1 h.rise l s, refine_slope u v h l s k⟩ q

theorem separated (u : Computes f a) (v : Computes f b) (h : Name z a)
    (l : i < j) (s : S j ≤ n) (r : p ≤ q) (k d : N M) :
    asc (point (clock a b k) n i p q) (point a n i p q)
      (point (clock a b k) n j d q) (point a n j d q) := by
  have c := segment u.1 v.1 k i n q r
  rw [point_end (clock_rise u.1 v.1 k i),point_end (h.rise _)] at c
  have e := segment u.1 v.1 k j n q (zle d)
  rw [point_zero _ _ s,point_zero _ _ s] at e
  exact c.trans ((nodes u v h (Sle.mpr l) (ll (le_of_lt (next j)) s) k q).trans e)

theorem interpolate (u : Computes f a) (v : Computes f b) (h : Name z a)
    (s : S i ≤ n) (t : S j ≤ n) (r : p ≤ q) (w : d ≤ q)
    (g : point (clock a b k) n i p q ≤ point (clock a b k) n j d q) :
    asc (point (clock a b k) n i p q) (point a n i p q)
      (point (clock a b k) n j d q) (point a n j d q) := by
  rcases total i j with (rfl|l)|l
  · rcases total p d with b'|b'
    · exact segment u.1 v.1 k _ n q b'
    exact (segment u.1 v.1 k _ n q (le_of_lt b')).lt_or_eq g
  · exact separated u v h l t r k d
  exact (separated u v h l s w k p).lt_or_eq g

/-- Cross-multiply arbitrary denominators q and e after choosing any
common mesh n large enough for the two segments. The scaled abscissa
uses denominator q*e*2^(n+k) and ordinate uses q*e*2^n. -/
theorem interpolate_cross (u : Computes f a) (v : Computes f b) (h : Name z a)
    (s : S i ≤ n) (t : S j ≤ n) (r : p ≤ q) (w : d ≤ e)
    (g : times (point (clock a b k) n i p q) e ≤ times (point (clock a b k) n j d e) q) :
    asc (times (point (clock a b k) n i p q) e) (times (point a n i p q) e)
      (times (point (clock a b k) n j d e) q) (times (point a n j d e) q) := by
  rw [← point_mult,← point_mult,times_comm e q] at g
  rw [← point_mult,← point_mult,← point_mult,← point_mult,times_comm e q]
  exact interpolate u v h s t (times_mono r _) (by rw [times_comm q e]; exact times_mono w _) g

theorem interpolate_unique (u : Computes f a) (v : Computes f b) (h : Name z a)
    (s : S i ≤ n) (t : S j ≤ n) (r : p ≤ q) (w : d ≤ e)
    (g : times (point (clock a b k) n i p q) e = times (point (clock a b k) n j d e) q) :
    times (point a n i p q) e = times (point a n j d e) q :=
  anti (interpolate_cross u v h s t r w (Or.inl g)).1
    (interpolate_cross u v h t s w r (Or.inl g.symm)).1

end FirstJump.Transfer.Internal
