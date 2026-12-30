import FirstJump.Transfer.Internal.Continuity

/-! Convergence of the real-input names when their arguments approach the source from below. -/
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
variable {c : Real M} {t : N M}

theorem crossing_late (u : Computes f a) (v : Computes f b)
    (l : ∀ n, clock a b k n ≤ rank r (plus n k)) (e : rank r (plus i k) ≤ rank c (plus i k))
    (h : plus i k ≤ n) (w : Cross (clock a b k) k (query c n) j) : i ≤ j := by
  apply (total _ _).resolve_right
  intro g
  obtain ⟨d,p⟩ := apart (Sle.mpr g)
  obtain ⟨q,rfl⟩ := apart h
  have s := rise_more (clockIn u v k) (clock_rise u.1 v.1 k) (S j) d
  rw [← p] at s
  have z := ll (stretch_mono q (ll s (ll (l _) e))) (rankLower c _ _)
  have eqn : plus (plus i k) q = plus (plus (S j) k) (plus d q) := by
    rw [p,IU821FO.add_assoc (S j),comm d k,← IU821FO.add_assoc,IU821FO.add_assoc]
  have y := stretch_mono (plus (S j) k) z
  rw [← stretch_assoc,← stretch_assoc,← IU821FO.add_assoc,comm (plus d q),← eqn] at y
  rw [Cross,query,lo_cp,hi_cp,times_comm,times_pow] at w
  exact nlt y w

theorem trace_limit (u : Computes f a) (v : Computes f b) (ha : Name z a) (hb : Name r b)
    (l : ∀ n, clock a b k n ≤ rank r (plus n k)) (e : Below z t) :
    ∃ m, ∀ c, Domain r c → rank r m ≤ rank c m → ∀ n, m ≤ n →
      times (lo t) (hi (trace (clock a b k) a k c n)) <
        times (lo (trace (clock a b k) a k c n)) (hi t) := by
  obtain ⟨i,h⟩ := tends u.1 ha e
  refine ⟨plus i k,fun c g s n p => ?_⟩
  have j := chosen u v hb l g n
  have q := parameter (clock0 u.1 v.1 k) (clock_rise u.1 v.1 k _) j
  rw [trace,answer,hi_cp,lo_cp,times_comm (lo t),times_scale,times_comm _ (lo t)]
  exact h _ (crossing_late u v l s p j.1) _ _ (llt (zle _) q)

end FirstJump.Transfer.Internal
