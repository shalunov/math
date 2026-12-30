import FirstJump.Transfer.Internal.Rational

/-! Strictness of the ordinate and convergence to the prescribed endpoint in the internal rational order. -/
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
variable {d p q t : N M}

/-- A relative random cannot stay at the lower endpoint of any cylinder.
The offending stream simply emits that endpoint's longer prefixes. -/
theorem strict_prefix (h : MartinLof y z) (m : N M) :
    ∃ n, stretch (rank z m) n < rank z (plus m n) := by
  let A := fun j => window (plus m (S j)) (stretch (rank z m) (S j)) 1
  have t : Computes (bit y) (fun i => plus m (S i)) := (kon m).add ident.succ
  obtain ⟨U,⟨f,u,v⟩,g⟩ := emit_decidable t (A:=A) (fun _ => windowL _ _ _)
    (windowPC t (shiftPC (kon _) ident.succ) (kon _)) (P:=fun j i => i = j)
    (Check.eq ident.right ident.left)
  have b : Budget U := by
    intro j n
    apply clopen_cost (stageR U j n) (stageL U j n) (Q:=A j) (windowR _ _ _) (windowL _ _ _)
    · intro x l
      obtain ⟨i,rfl,p⟩ := (g j x).mp (stage_open _ l)
      exact p
    apply ll (stretch_mono _ (window_size_le _ _ _))
    rw [pow,stretch_assoc]
    exact stretch_mono _ (Sle.mpr (pow_pos m))
  obtain ⟨j,s⟩ := h f U u v b
  refine ⟨S j,(total _ _).resolve_left ?_⟩
  intro l
  apply s
  refine (g _ _).mpr ⟨j,rfl,rankLower _ _ _,?_⟩
  rw [show (1:N M) = S 0 from rfl,ps _ 0,p0]
  exact ltS.mpr l

theorem line_upper (h : Name z a) (c : p ≤ q) (i : N M) :
    line a i p q ≤ times (rank z (S i)) q := by
  have l := times_mono c (inc a i)
  rw [times_comm p,times_comm q] at l
  have r := monoR (times (ev (a i)) q) l
  rw [← add_times,inc,cut_eq (h.rise i)] at r
  exact ll r (times_mono (h.low _) _)

theorem below_line (h : Name z a) (hz : MartinLof y z) (c : p < q) (i : N M) :
    Below z (cp (line a i p q) (stretch q (S i))) := by
  obtain ⟨d,e⟩ := strict_prefix hz (S i)
  refine ⟨plus (S i) d,?_⟩
  rw [lo_cp,hi_cp,times_comm,times_scale,times_comm q,comm (S i) d,stretch_assoc]
  apply stretch_lt
  apply llt (stretch_mono d (line_upper h (le_of_lt c) i))
  rw [← times_scale]
  rw [comm (S i) d] at e
  exact RR.Internal.Energy.strict_times e (llt (zle _) c)

theorem answer_below (u : Inside a) (v : Inside b) (ha : Name z a) (hz : MartinLof y z)
    (g : Machine.Smallest (Cross (clock a b k) k t) i) :
    0 < hi (answer (clock a b k) a k t i) ∧ Below z (answer (clock a b k) a k t i) := by
  have m := parameter (clock0 u v k) (clock_rise u v k i) g
  refine ⟨?_,below_line ha hz m i⟩
  rw [answer,hi_cp]
  have e := stretch_lt (S i) (llt (zle _) m)
  rwa [zero_stretch] at e

/-- For each strict rational lower bound on the endpoint, all ordinates
on all sufficiently late segments are above that bound. -/
theorem tends (u : Inside a) (h : Name z a) (g : Below z t) :
    ∃ m, ∀ i, m ≤ i → ∀ p q, 0 < q →
      stretch (times (lo t) q) (S i) < times (line a i p q) (hi t) := by
  obtain ⟨m,e⟩ := g
  obtain ⟨d,c⟩ := h.near m
  refine ⟨plus m d,fun i l p q v => ?_⟩
  obtain ⟨s,rfl⟩ := apart l
  have z := stretch_lt d e
  rw [← stretch_assoc,← times_scale] at z
  have r := stretch_lt s (tll z (times_mono c (hi t)))
  rw [← stretch_assoc,← times_scale] at r
  have j := tll r (times_mono (rise_more u h.rise (plus m d) s) (hi t))
  rw [stretch_s,← times_scale,line]
  apply tll _ (times_mono (leP _ _) _)
  have x := RR.Internal.Energy.strict_times j v
  rw [mult_assoc _ (hi t),times_comm (hi t),← mult_assoc] at x
  rw [ev,add_times,add_times]
  simp only [plus_eq] at x ⊢
  grind

end FirstJump.Transfer.Internal
