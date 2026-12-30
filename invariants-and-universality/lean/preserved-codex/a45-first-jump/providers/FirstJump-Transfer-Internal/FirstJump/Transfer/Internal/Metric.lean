import FirstJump.Transfer.Internal.Trace

/-! Metric comparisons in the internal rational order by cross multiplication. -/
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
variable {c d : Real M} {p q p' q' t e : N M}

theorem point_cross (x : Fn M) (i j p q q' : N M) :
    times (point x (plus (S i) (S j)) i p q) q' =
      times (line x i p q) (stretch q' (S j)) := by
  rw [point,refineAt,Exit.cut_plus,times_scale,times_comm _ (stretch _ _),times_scale,times_comm q']

theorem asc_cancel (u : asc (stretch i n) (stretch j n) (stretch p n) (stretch q n)) :
    asc i j p q := by
  refine ⟨cancel_stretch u.1,?_⟩
  have c := u.2
  rw [← stretch_add,← stretch_add] at c
  exact cancel_stretch c

theorem scale_line (g : x 0 = 0) (h : Machine.Smallest (Cross x k (query c m)) i) :
    stretch (line x i (fracP x k (query c m) i) (fracQ x (query c m) i)) m =
      times (stretch (rank c m) k) (hi (answer x a k (query c m) i)) := by
  rw [exact_input g h,query,lo_cp,answer,hi_cp,fracQ,hi_cp,times_comm _ (pow _),times_pow]
  rw [times_comm _ (stretch (rank _ _) _),times_scale]
  rw [times_scale,times_comm (rank _ _) (stretch _ _),times_scale,times_scale,times_comm (inc _ _)]
  simp only [← stretch_assoc]
  simp only [plus_eq]
  congr 1
  grind

theorem scaled_point (g : x 0 = 0) (h : Machine.Smallest (Cross x k (query c m)) i)
    (v : m ≤ n) (j q' : N M) :
    stretch (times (point x (plus (S i) (S j)) i (fracP x k (query c m) i)
      (fracQ x (query c m) i)) q') n =
      times (stretch (refineAt n m (rank c m)) k)
        (times (hi (answer x a k (query c m) i)) (stretch q' (S j))) := by
  rw [point_cross,← times_scale]
  have z : stretch (line x i (fracP x k (query c m) i) (fracQ x (query c m) i)) n =
      times (stretch (refineAt n m (rank c m)) k) (hi (answer x a k (query c m) i)) := by
    obtain ⟨e,rfl⟩ := apart v
    rw [stretch_assoc,scale_line (a:=a) g h,refineAt,Exit.cut_plus,stretch_swap (rank _ _) e k,
      times_scale,times_scale,times_scale]
  rw [z,mult_assoc]

def Metric (k n u v s t : N M) :=
  let den := times (hi s) (hi t)
  asc (times (stretch u k) den) (stretch (times (lo s) (hi t)) n)
      (times (stretch v k) den) (stretch (times (lo t) (hi s)) n)

/-- The abscissae are lower endpoints with common denominator 2^n.
The ordinates are arbitrary rational answers from the compiled evaluator. -/
theorem metric (u : Computes f a) (v : Computes f b) (ha : Name z a)
    (g : Machine.Smallest (Cross (clock a b k) k (query c m)) i)
    (h : Machine.Smallest (Cross (clock a b k) k (query d t)) j)
    (r : m ≤ n) (s : t ≤ n)
    (w : refineAt n m (rank c m) ≤ refineAt n t (rank d t)) :
    Metric k n (refineAt n m (rank c m)) (refineAt n t (rank d t))
      (answer (clock a b k) a k (query c m) i) (answer (clock a b k) a k (query d t) j) := by
  let x := clock a b k
  let p := fracP x k (query c m) i
  let q := fracQ x (query c m) i
  let e := fracP x k (query d t) j
  let l := fracQ x (query d t) j
  let A := answer x a k (query c m) i
  let B := answer x a k (query d t) j
  let D := times (hi A) (hi B)
  have one : stretch (times (point x (plus (S i) (S j)) i p q) l) n =
      times (stretch (refineAt n m (rank c m)) k) D := by
    rw [scaled_point (a:=a) (clock0 u.1 v.1 k) g r]
    simp only [D,A,B,answer,hi_cp]
    rfl
  have two : stretch (times (point x (plus (S i) (S j)) j e l) q) n =
      times (stretch (refineAt n t (rank d t)) k) D := by
    rw [comm (S i) (S j),scaled_point (a:=a) (clock0 u.1 v.1 k) h s]
    unfold D
    rw [times_comm (hi A) (hi B)]
    simp only [A,B,answer,hi_cp]
    rfl
  have ord := times_mono (stretch_mono k w) D
  rw [← one,← two] at ord
  have l₁ := parameter (clock0 u.1 v.1 k) (clock_rise u.1 v.1 k _) g
  have l₂ := parameter (clock0 u.1 v.1 k) (clock_rise u.1 v.1 k _) h
  have m₀ := (interpolate_cross u v ha (leP _ _) (leQ _ _) (le_of_lt l₁) (le_of_lt l₂)
    (cancel_stretch ord)).refine n
  rw [one,two,point_cross,comm (S i) (S j),point_cross] at m₀
  simp only [Metric,answer,lo_cp,hi_cp]
  simp only [D,A,B,answer,hi_cp] at m₀
  exact m₀

end FirstJump.Transfer.Internal
