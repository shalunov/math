import R8111Defense

/-! Original and local turns on a full-history residual. Every pruned subtree of that residual includes its stem, by internal induction. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Reachability
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {a b c d : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {r : Prop} {B L H R X Y G Q F f g h p s x y z α β : M.obj} {n m k : N M}


theorem turn_next (r : Prop) (n : N M) : Turn r (S n) ↔ ¬Turn r n := by
  rcases parity n with ⟨i,rfl|rfl⟩
  · rw [turn_odd,turn_even]
  rw [← evS,turn_even,turn_odd,not_not]

def firstSide (n : N M) := Turn True n

theorem first_at (n : N M) : Turn (firstSide n) n := by
  simp only [firstSide,Turn,iff_true,iff_self]

theorem local_turn (n i : N M) : Turn (firstSide n) (plus n i) ↔ Turn True i := by
  apply D.ind (r:=fun j => Turn (firstSide n) (plus n j) ↔ Turn True j) _ _ _ i
  · let j := Num.norm (V.root M)
    exact (turnD (firstSide n) ((Num.const n).add j)).iff (turnD True j)
  · rw [p0]
    exact iff_of_true (first_at n) (by rw [← ev0,turn_even]; trivial)
  intro j ih
  rw [ps,turn_next,turn_next,ih]

theorem other_turn (n i : N M) : Turn (¬firstSide n) (plus n i) ↔ Turn False i := by
  have e (r : Prop) (m : N M) : Turn (¬r) m ↔ ¬Turn r m := by
    rcases parity m with ⟨j,rfl|rfl⟩
    · rw [turn_even,turn_even]
    rw [turn_odd,turn_odd]
  rw [e,local_turn]
  rcases parity i with ⟨j,rfl|rfl⟩
  · rw [turn_even,turn_even]; exact not_true
  rw [turn_odd,turn_odd]
  simp

theorem unrestrict (a : Challenge.Pruned T R) (q : Challenge.Pruned a.tree Q) :
    Challenge.Pruned T Q :=
  ⟨fun _ t => a.sub _ (q.sub _ t),q.root,q.closed,q.nextMove⟩

theorem forced_prefix (d : Challenge.Pruned T R)
    (v : M.mem g (Challenge.residual T R f)) (l : depth T g ≤ depth T f) :
    cut f (depth T g) = g := by
  obtain ⟨u,c⟩ := (Challenge.mem_res _ _ _ _).mp v
  rcases c with b|b
  · exact (Challenge.common (Challenge.same (d.sub _ u)) b (d.sub _ u) l).2
  exact b.2

theorem stem_mem (d : Challenge.Pruned T R) (a : M.mem f R)
    (q : Challenge.Pruned (d.res a).tree Q) : M.mem f Q := by
  have all (i : N M) : i ≤ depth T f → M.mem (cut f i) Q := by
    apply D.ind (r:=fun j => j ≤ depth T f → M.mem (cut f j) Q) _ _ _ i
    · let j := Num.norm (V.root M)
      exact (j.le (Num.const (depth T f))).imp ((cutD (V.const f) j).mem (V.const Q))
    · intro _
      rw [Challenge.cut_zero]
      exact q.root
    intro j ih l
    have u := le_of_lt (Sle.mp l)
    obtain ⟨x,t,h⟩ := (unrestrict (d.res a) q).nextMove _ (ih u)
    have b := (unrestrict (d.res a) q).sub _ (ih u)
    have w : depth T (snoc (cut f j) (depth T (cut f j)) x) = S j := by
      change lengthAt M _ _ = _
      rw [((finite_node (T:=T) b).snoc_map t).length,Challenge.dcut (d.sub _ a) u]
    have k := forced_prefix (f:=f) d (q.sub _ h) (w.symm ▸ l)
    rw [w] at k
    rw [k]
    exact h
  have t := all _ (refl _)
  rwa [(finite_node (T:=T) (d.sub _ a)).cut_self] at t

theorem Defense.second (d : Challenge.Pruned T R) (a : M.mem f R)
    (q : Defense (d.res a).tree H (firstSide (depth T f)) X Q) :
    Challenge.Second T f R Q := by
  refine ⟨unrestrict (d.res a) q.pruned,stem_mem d a q.pruned,q.pruned.sub,?_⟩
  intro g v b i e u x t h
  have j : Turn (firstSide (depth T f)) (depth T g) := by
    rw [e]; exact (local_turn _ _).mpr u
  exact q.all_moves _ v j x ⟨t,(Challenge.residual_move d (q.pruned.sub _ v) b t).mpr h⟩

end IU8111DC.TreeGame.Reachability
