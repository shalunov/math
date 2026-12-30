import FirstJump.Transfer.Internal.Round
import FirstJump.Minima.Internal

/-! Specialize to the exact arbitrary-rational approximation interface of the Minima provider. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal.Cubical
noncomputable section
namespace FirstJump.Transfer.Internal
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {a b f x : Fn M} {z r y U V : Real M} {i j k m n w : N M}

open RR.Internal.Rounding FirstJump.Minima.Internal

theorem rounded_low (h : RationalName z a b) (n : N M) : rounded a b n ≤ rank z n := by
  rcases zle (rounded a b n) with q|q
  · rw [← q]; exact zle _
  have e := (h.2.2 n (rounded a b n)).mp ⟨n,rounded_strict (refl _) q⟩
  obtain ⟨i,g⟩ := e
  exact dyadic_below g

theorem rounded_rise (h : RationalName z a b) (n : N M) :
    ev (rounded a b n) ≤ rounded a b (S n) := by
  rcases zle (rounded a b n) with q|q
  · rw [← q,ev,p0]; exact zle _
  apply le_rounded
  · rw [pow,stretch_s]
    exact double_le (ll (rounded_low h _) (le_of_lt (rank_bound _ _)))
  have l := cut_later (h.1 (S n)) (h.2.1 _ _ (le_of_lt (next n))) (rounded_strict (refl _) q)
  rw [ev,times_add,stretch_s]
  have g := stretch_lt (1:N M) l
  rw [show (1:N M) = S 0 from rfl,stretch_s,stretch_s,stretch_zero,stretch_zero] at g
  exact g

theorem rounded_near (h : RationalName z a b) (hz : MartinLof y z) (m : N M) :
    ∃ n, stretch (rank z m) n ≤ rounded a b (plus m n) := by
  obtain ⟨d,l⟩ := strict_prefix hz m
  have e := stretch_lt m l
  rw [← stretch_assoc,comm d m] at e
  obtain ⟨s,g⟩ := (h.2.2 m (rank z m)).mpr ⟨plus m d,e⟩
  have q := cut_later (h.1 (plus m s)) (h.2.1 _ _ (leQ m s)) g
  refine ⟨s,le_rounded ?_ ?_⟩
  · rw [pow,stretch_assoc]
    exact stretch_mono _ (le_of_lt (rank_bound _ _))
  rw [times_comm,times_scale,times_comm (rank z m),stretch_assoc (a _)]
  exact stretch_lt s q

theorem rational_name (r : RationalLeftCE y z) (hz : MartinLof y z) :
    ∃ a, Computes (bit y) a ∧ Name z a := by
  obtain ⟨a,b,u,v,h⟩ := r
  refine ⟨rounded a b,rounded_pc u v,?_,rounded_rise h,rounded_low h,rounded_near h hz⟩
  have t := rounded_low h 0
  rw [rank_zero] at t
  exact anti t (zle _)

end FirstJump.Transfer.Internal
