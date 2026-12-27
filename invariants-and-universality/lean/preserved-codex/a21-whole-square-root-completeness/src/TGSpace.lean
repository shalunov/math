import TGOrbit

/-! Enough actual high bits to store an entire low-prefix representative
as a cyclic displacement. The map is triangular and uses no extra rows. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.TraceGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
variable {n d : ℕ}

theorem rank_le (T : Trees) (n : ℕ) : Variable.rank T n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => have := rank_step T n; omega

theorem room_sq (n : ℕ) : (n+1)^2 ≤ 4*2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases ht : n = 0
    · subst n; decide
    by_cases hs : n = 1
    · subst n; decide
    rw [pow_succ 2 n]
    have hh : 2 ≤ n := by omega
    nlinarith [Nat.mul_le_mul hh hh]

theorem room_tag {t : ℕ} (ht : t ≤ n+1) : n*(t+1) ≤ dim (n+1)-n := by
  have he : 2^(n+1) ≤ Scale.E (n+1) := by rw [Scale.E_eq]; omega
  have hq := room_sq n
  have hl := Nat.mul_le_mul_left n (Nat.succ_le_succ ht)
  unfold dim
  rw [pow_succ] at he
  apply Nat.le_sub_of_add_le
  nlinarith

def encodeTrace {t : ℕ} (ht : t ≤ n+1) : Trace n (t+1) ↪ Fin (keys n) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Trace,Low,Fintype.card_fun,Fintype.card_fin,ZMod.card,← pow_mul]
    exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (room_tag ht)))

instance (n : ℕ) : NeZero (keys n) := ⟨(pow_pos (by decide : 0 < (2:ℕ)) _).ne'⟩

variable (T : Trees)

def badge (x : Code (n+1) d) (i : Fin d) : Fin (keys n) :=
  if h : i.val ≤ n+1 then encodeTrace h (orbitRep T (lowPrefix x i)) else 0

theorem badge_exact (x y : Code (n+1) d) (i : Fin d) (h : i.val ≤ n+1) :
    badge T x i = badge T y i ↔ lowPrefix y i ∈ orbit T (lowPrefix x i) := by
  rw [badge,badge,dite_eq_left h,dite_eq_left h,EmbeddingLike.apply_eq_iff_eq,orbitRep_iff]

theorem badge_eq {x y : Code (n+1) d} (h : ∀ j, lo (x j) = lo (y j)) (i : Fin d) :
    badge T x i = badge T y i := by
  have he : lowPrefix x i = lowPrefix y i := funext fun j => h _
  simp only [badge,he]

def encode (x : Code (n+1) d) (i : Fin d) : Vec (n+1) :=
  (split (nextBound n)).symm (lo (x i),key (x i)+badge T x i)

def decode (x : Code (n+1) d) (i : Fin d) : Vec (n+1) :=
  (split (nextBound n)).symm (lo (x i),key (x i)-badge T x i)

theorem low_encode (x : Code (n+1) d) (i : Fin d) : lo (encode T x i) = lo (x i) := by
  rw [lo,encode,apply_symm_apply]

theorem high_encode (x : Code (n+1) d) (i : Fin d) :
    key (encode T x i) = key (x i)+badge T x i := by
  rw [key,encode,apply_symm_apply]

def chart (n d : ℕ) : Perm (Code (n+1) d) where
  toFun := encode T
  invFun := decode T
  left_inv x := by
    funext i
    rw [decode,low_encode,high_encode,badge_eq T (low_encode T x),add_sub_cancel_right]
    exact (split (nextBound n)).symm_apply_apply _
  right_inv x := by
    have hh (i : Fin d) : lo (decode T x i) = lo (x i) := by rw [lo,decode,apply_symm_apply]
    have hk (i : Fin d) : key (decode T x i) = key (x i)-badge T x i := by
      rw [key,decode,apply_symm_apply]
    funext i
    rw [encode,hh,hk,badge_eq T hh,sub_add_cancel]
    exact (split (nextBound n)).symm_apply_apply _

end ToralAbC.Nested.TraceGauge
