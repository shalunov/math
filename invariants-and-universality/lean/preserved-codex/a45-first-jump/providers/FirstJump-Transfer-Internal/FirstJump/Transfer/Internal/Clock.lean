import FirstJump.Transfer.Internal.Mesh

/-! Integer numerators for the Solovay comparison. At stage i the two
approximations have denominator 2^i, while the clock has denominator
2^(i+k). Repetition of an approximation is allowed. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal.Cubical
noncomputable section
namespace FirstJump.Transfer.Internal
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 4400000
set_option maxRecDepth 5500
variable {a b f g d : Fn M} {r z : Real M} {i j k m n : N M}

/-- A binary left name. The last condition says that every lower endpoint
of a prefix of the limit is eventually reached by an approximant. -/
structure Name (r : Real M) (a : Fn M) : Prop where
  zero : a 0 = 0
  rise : ∀ i, ev (a i) ≤ a (S i)
  low : ∀ i, a i ≤ rank r i
  near : ∀ m, ∃ n, stretch (rank r m) n ≤ a (plus m n)

def inc (a : Fn M) (i : N M) := cut (a (S i)) (ev (a i))
def later (a b : N M) := if a < b then b else a
def tick (a b : Fn M) (k i u : N M) :=
  plus (ev (later u (stretch (b i) k))) (inc a i)
def clock (a b : Fn M) (k : N M) := iter 0 (tick a b k)
def anchor (a b : Fn M) (k i : N M) :=
  ev (later (clock a b k i) (stretch (b i) k))

theorem later_lo (a b : N M) : a ≤ later a b ∧ b ≤ later a b := by
  unfold later
  split
  next h => exact ⟨le_of_lt h,refl _⟩
  next h => exact ⟨refl _,(total _ _).resolve_right h⟩

theorem later_le (u : i ≤ n) (v : j ≤ n) : later i j ≤ n := by
  unfold later; split <;> assumption

theorem incPC (u : Computes f a) (v : Computes f d) :
    Computes f (fun i => inc a (d i)) :=
  (u.ap v.succ).cut ((u.ap v).add (u.ap v))

theorem laterPC (u : Computes f a) (v : Computes f b) :
    Computes f (fun i => later (a i) (b i)) := u.iflt v v u

theorem clockPC (u : Computes f a) (v : Computes f b) (p : Computes f g) (q : Computes f d) :
    Computes f (fun i => clock a b (g i) (d i)) := by
  have w := laterPC ident.right.right (shiftPC (v.ap ident.right.left) (p.ap ident.left))
  exact loop (s:=fun i => tick a b (g i)) q (kon _) ((w.add w).add (incPC u ident.right.left))

theorem anchorPC (u : Computes f a) (v : Computes f b) (p : Computes f g) (q : Computes f d) :
    Computes f (fun i => anchor a b (g i) (d i)) := by
  have w := laterPC (clockPC u v p q) (shiftPC (v.ap q) p)
  exact w.add w

theorem clockIn (u : Computes f a) (v : Computes f b) (k : N M) :
    Inside (clock a b k) := (clockPC u v (kon k) ident).1

theorem tickStep (u : Inside a) (v : Inside b) (k : N M) : Step (tick a b k) := by
  intro Γ A i j r s
  have h := stretchD ((FnV.fixed v).call r) (Num.const k)
  have l := Num.cond (s.lt h) h s
  let w := (FnV.fixed u).call r
  exact (l.add l).add (((FnV.fixed u).call r.s).cut (w.add w))

theorem clock0 (u : Inside a) (v : Inside b) (k : N M) : clock a b k 0 = 0 :=
  iter_zero _ (tickStep u v k)
theorem clockS (u : Inside a) (v : Inside b) (k n : N M) :
    clock a b k (S n) = plus (anchor a b k n) (inc a n) := iter_succ _ (tickStep u v k) _

theorem double_le (h : i ≤ j) : ev i ≤ ev j := sum_mono h h
theorem clock_anchor (a b : Fn M) (k n : N M) :
    ev (clock a b k n) ≤ anchor a b k n := double_le (later_lo _ _).1

theorem rise_more (u : Inside a) (s : ∀ i, ev (a i) ≤ a (S i)) (i n : N M) :
    stretch (a i) n ≤ a (plus i n) := by
  apply D.ind (r:=fun n => stretch (a i) n ≤ a (plus i n)) _ _ _ n
  · let l := Num.norm (V.root M)
    exact (stretchD (Num.const _) l).le ((FnV.fixed u).call ((Num.const _).add l))
  · rw [p0,stretch_zero]; exact refl _
  intro m h
  rw [stretch_s,ps]
  exact ll (double_le h) (s _)

theorem clock_rise (u : Inside a) (v : Inside b) (k i : N M) :
    ev (clock a b k i) ≤ clock a b k (S i) := by
  rw [clockS u v]
  exact ll (clock_anchor _ _ _ _) (leP _ _)

theorem clock_b (u : Inside a) (v : Inside b) (k i : N M) :
    stretch (b i) (S k) ≤ clock a b k (S i) := by
  rw [clockS u v,stretch_s]
  exact ll (double_le (later_lo _ _).2) (leP _ _)

/-- The total increase in ordinate between any two clock nodes is at
most 2^k times their abscissa difference. The denominators cancel. -/
theorem clock_slope (u : Computes f a) (v : Computes f b) (h : Name z a)
    (k i n : N M) :
    plus (a (plus i n)) (stretch (clock a b k i) n) ≤
    plus (clock a b k (plus i n)) (stretch (a i) n) := by
  apply D.ind (r:=fun n => plus (a (plus i n)) (stretch (clock a b k i) n) ≤
    plus (clock a b k (plus i n)) (stretch (a i) n)) _ _ _ n
  · let l := Num.norm (V.root M)
    let j := (Num.const i).add l
    exact (((FnV.fixed u.1).call j).add (stretchD (Num.const _) l)).le
      (((FnV.fixed (clockIn u v k)).call j).add (stretchD (Num.const _) l))
  · rw [p0,stretch_zero,stretch_zero,comm]; exact refl _
  intro m t
  rw [ps,clockS u.1 v.1,stretch_s,stretch_s]
  have w := cut_eq (h.rise (plus i m))
  change plus (ev (a (plus i m))) (inc a (plus i m)) = _ at w
  have p := clock_anchor a b k (plus i m)
  simp only [ev,plus_eq] at w p t ⊢
  grind

end FirstJump.Transfer.Internal
