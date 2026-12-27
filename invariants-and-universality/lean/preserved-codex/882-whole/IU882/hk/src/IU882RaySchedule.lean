import IU882RayMatch
open IU823FO IU16410 IU882 Classical
noncomputable section
namespace IU882.Ray
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M}
variable {o x y z w : Fn M}

variable {f g h : Fn M}

def tick (first : Prop) (f g h : Fn M) (n z : N M) :=
  let s := other M first
  let B := lo z
  let u := update first f n (lo (hi z)) (catchup s 0 B)
  let C := paint B 0 (hi u)
  let v := update first g n (lo (hi (hi z))) (catchup s 1 C)
  let D := paint C 1 (hi v)
  let w := update first h n (hi (hi (hi z))) (catchup s (two M) D)
  cp (paint D (two M) (hi w)) (cp u (cp v w))

theorem tickStep (first : Prop) (a : Inside f) (b : Inside g) (c : Inside h) :
    Step (tick first f g h) := by
  intro Γ A i j n z
  let s := other M first
  have u := dUpdate first a n z.hi.lo (dCatch s 0 z.lo)
  have B := dPaint z.lo (Num.const 0) u.hi
  have v := dUpdate first b n z.hi.hi.lo (dCatch s 1 B)
  have C := dPaint B (Num.const 1) v.hi
  have w := dUpdate first c n z.hi.hi.hi (dCatch s (two M) C)
  exact (dPaint C (Num.const (two M)) w.hi).cp (u.cp (v.cp w))

def shift (j : N M) (B x : Fn M) (n : N M) := paint (B n) j (hi (x (S n)))
def actions (s j : N M) (B : Fn M) (n : N M) := catchup s j (B n)

theorem inShift (j : N M) (a : Inside x) (b : Inside y) : Inside (shift j x y) := by
  obtain ⟨_,rfl⟩ := a.repr; obtain ⟨_,rfl⟩ := b.repr
  apply graph_exists; apply dPaint <;> fd
theorem inActions (s j : N M) (a : Inside x) : Inside (actions s j x) := by
  obtain ⟨_,rfl⟩ := a.repr; apply graph_exists; apply dCatch; fd

def Tracks (first : Prop) (j : N M) (f B x : Fn M) :=
  Inside x ∧ x 0 = start first f ∧
    ∀ n, x (S n) = update first f n (x n) (actions (other M first) j B n)

theorem schedule (first : Prop) (a : Inside f) (b : Inside g) (c : Inside h) (L : N M) :
    ∃ B x y z : Fn M, Inside B ∧ lo (B 0) = L ∧
      Tracks first 0 f B x ∧ Tracks first 1 g (shift 0 B x) y ∧
      Tracks first (two M) h (shift 1 (shift 0 B x) y) z ∧
      ∀ n, B (S n) = shift (two M) (shift 1 (shift 0 B x) y) z n := by
  let init := cp (cp L 0) (cp (start first f) (cp (start first g) (start first h)))
  let T := iter init (tick first f g h)
  have t : Step (tick first f g h) := tickStep first a b c
  have T0 : T 0 = init := iter_zero init t
  have TS (n) : T (S n) = tick first f g h n (T n) := iter_succ init t n
  have ti : Inside T := by
    apply graph_exists
    apply Num.iter (Num.const _) (by fd)
    apply t <;> fd
  have k := (Computes.self ti)
  refine ⟨fun n => lo (T n),fun n => lo (hi (T n)),fun n => lo (hi (hi (T n))),
    fun n => hi (hi (hi (T n))),k.left.1,?_,⟨k.right.left.1,?_,?_⟩,
    ⟨k.right.right.left.1,?_,?_⟩,⟨k.right.right.right.1,?_,?_⟩,?_⟩
  all_goals try simp only [T0,init,lo_cp,hi_cp]
  all_goals intro i; simp only [actions,shift,TS,tick,lo_cp,hi_cp]
end IU882.Ray
