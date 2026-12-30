import FirstJump.Transfer.Internal.Grid

/-! An exact affine segment at internal rational parameters. Both coordinates use the same coefficient p/q. The x coordinate carries k additional binary places. -/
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
variable {p q d l g e t w' i' j' : N M}

theorem multPC (u : Computes f a) (v : Computes f b) :
    Computes f (fun i => times (a i) (b i)) :=
  loop (s:=fun i => addRow (fun _ => a i)) v (kon _) (ident.right.right.add (u.ap ident.left))

theorem mult_assoc (i j k : N M) : times (times i j) k = times i (times j k) := by
  apply D.ind (r:=fun n => times (times i j) n = times i (times j n)) _ _ _ k
  · let l := Num.norm (V.root M)
    exact (timesD (Num.const _) l).eq (timesD (Num.const _) (timesD (Num.const _) l))
  · rw [times_zero,times_zero,times_zero]
  intro m h
  rw [times_s,h,times_s,times_add]

/-- Ordinates increase and the scaled increment does not exceed the
abscissa increment. -/
def asc (x y u v : N M) : Prop := y ≤ v ∧ plus v x ≤ plus y u

theorem asc.trans (h : asc i j k l) (g : asc k l p q) : asc i j p q := by
  refine ⟨ll h.1 g.1,?_⟩
  have d := h.2
  have e := g.2
  simp only [plus_eq] at d e ⊢
  grind

theorem asc.lt_or_eq (h : asc i j k l) (s : k ≤ i) : asc k l i j := by
  unfold asc at *
  simp only [plus_eq] at h ⊢
  grind

theorem asc.mult (h : asc i j k l) (t : N M) :
    asc (times i t) (times j t) (times k t) (times l t) := by
  refine ⟨times_mono h.1 _,?_⟩
  rw [← add_times,← add_times]
  exact times_mono h.2 _

theorem asc.refine (h : asc i j k l) (t : N M) :
    asc (stretch i t) (stretch j t) (stretch k t) (stretch l t) := by
  refine ⟨stretch_mono _ h.1,?_⟩
  rw [← stretch_add,← stretch_add]
  exact stretch_mono _ h.2

def line (a : Fn M) (i p q : N M) := plus (times (ev (a i)) q) (times (inc a i) p)
def point (a : Fn M) (n i p q : N M) := refineAt n (S i) (line a i p q)
def node (a : Fn M) (n i q : N M) := times (refineAt n i (a i)) q

theorem linePC {s c t : Fn M} (u : Computes f a) (v : Computes f s)
    (w : Computes f c) (d : Computes f t) :
    Computes f (fun i => line a (s i) (c i) (t i)) :=
  (multPC ((u.ap v).add (u.ap v)) d).add (multPC (incPC u v) w)

theorem point_mult (a : Fn M) (n i p q d : N M) :
    point a n i (times p d) (times q d) = times (point a n i p q) d := by
  rw [point,point,refineAt,refineAt,line,line,times_scale,add_times,mult_assoc,mult_assoc]

theorem point_zero (a : Fn M) (q : N M) (h : S i ≤ n) : point a n i 0 q = node a n i q := by
  have e : cut n i = S (cut n (S i)) := by
    apply cancel (a:=i)
    rw [cut_eq (ll (le_of_lt (next i)) h),ps,← sp,cut_eq h]
  rw [point,node,refineAt,refineAt,line,times_zero,p0,times_scale,e,stretch_s]
  rw [ev,add_times,stretch_add]

theorem point_end (r : ev (a i) ≤ a (S i)) (n q : N M) :
    point a n i q q = node a n (S i) q := by
  rw [point,node,refineAt,refineAt,line,← add_times,inc,cut_eq r,times_scale]

theorem incBound (u : Inside a) (v : Inside b) (k i : N M) :
    inc a i ≤ inc (clock a b k) i := by
  have p := cut_eq (clock_rise u v k i)
  rw [clockS u v] at p
  have h := clock_anchor a b k i
  unfold inc
  rw [clockS u v]
  simp only [plus_eq,inc] at p h ⊢
  grind

theorem segment (u : Inside a) (v : Inside b) (k i n q : N M) (h : p ≤ d) :
    asc (point (clock a b k) n i p q) (point a n i p q)
      (point (clock a b k) n i d q) (point a n i d q) := by
  apply asc.refine
  obtain ⟨g,rfl⟩ := apart h
  have l := times_mono (incBound u v k i) g
  have e := zle (times (inc a i) g)
  simp only [asc,line,times_add]
  simp only [plus_eq]
  grind

end FirstJump.Transfer.Internal
