import FirstJump.Transfer.Internal.Metric

/-! Cauchy names of the full interpolation on the real interval below the source. The error after m input bits is bounded by 2^k/2^m. -/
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
variable {c d : Real M} {p q t : N M}

/-- Every pair of rational approximants at any two input positions obeys
the scaled Lipschitz inequality in the same physical coordinates. -/
theorem trace_lipschitz (u : Computes f a) (v : Computes f b) (ha : Name z a) (hb : Name r b)
    (l : ∀ n, clock a b k n ≤ rank r (plus n k)) (g : Domain r c) (h : Domain r d)
    (i : m ≤ n) (j : t ≤ n) (e : refineAt n m (rank c m) ≤ refineAt n t (rank d t)) :
    Metric k n (refineAt n m (rank c m)) (refineAt n t (rank d t))
      (trace (clock a b k) a k c m) (trace (clock a b k) a k d t) :=
  metric u v ha (chosen u v hb l g m) (chosen u v hb l h t) i j e

def CloseEnough (k m s t : N M) :=
  times (lo s) (hi t) ≤ times (lo t) (hi s) ∧
  stretch (times (lo t) (hi s)) m ≤
    plus (stretch (times (lo s) (hi t)) m) (stretch (times (hi s) (hi t)) k)

theorem close_step {s i j : N M} (h : Metric k (plus m n) (stretch i n) j s t)
    (l : j < stretch (S i) n) : CloseEnough k m s t := by
  obtain ⟨w,g⟩ := h
  refine ⟨cancel_stretch w,cancel_stretch (n:=n) ?_⟩
  rw [stretch_add,← stretch_assoc,← stretch_assoc]
  let D := times (hi s) (hi t)
  have p := times_mono (stretch_mono k (le_of_lt l)) D
  have u : times (stretch (stretch (S i) n) k) D =
      plus (times (stretch (stretch i n) k) D) (stretch (stretch D k) n) := by
    rw [show S i = plus i 1 by rw [show (1:N M) = S 0 from rfl,ps,p0],
      stretch_add,stretch_add,add_times,times_scale (stretch 1 n),times_scale 1 D n,unit_times,stretch_swap D]
  rw [u] at p
  unfold D at p
  simp only [plus_eq] at g p ⊢
  grind

theorem trace_cauchy (u : Computes f a) (v : Computes f b) (ha : Name z a) (hb : Name r b)
    (l : ∀ n, clock a b k n ≤ rank r (plus n k)) (g : Domain r c) (i : m ≤ n) :
    CloseEnough k m (trace (clock a b k) a k c m) (trace (clock a b k) a k c n) := by
  obtain ⟨s,rfl⟩ := apart i
  have t : refineAt (plus m s) m (rank c m) ≤ refineAt (plus m s) (plus m s) (rank c (plus m s)) := by
    rw [refineAt,refineAt,Exit.cut_plus,show cut (plus m s) (plus m s) = 0 by
        simpa only [p0] using Exit.cut_plus (plus m s) (0:N M),stretch_zero]
    exact rankLower _ _ _
  have o := trace_lipschitz u v ha hb l g g i (refl _) t
  rw [refineAt,refineAt,Exit.cut_plus,show cut (plus m s) (plus m s) = 0 by
        simpa only [p0] using Exit.cut_plus (plus m s) (0:N M),stretch_zero] at o
  exact close_step o (rank_grow c (next _) s)

end FirstJump.Transfer.Internal
