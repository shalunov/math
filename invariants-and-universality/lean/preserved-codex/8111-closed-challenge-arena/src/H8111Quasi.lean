import H8111Residual

/-! Player one in a residual game is the second local mover. Lengths of residual positions are counted from the stem. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {a b c d : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {A B X Y Z U R Q H f g h p s x y z : M.obj} {n m k l : N M}


def OpponentAll (T : Tree M) (f R Q : M.obj) :=
  ∀ g, M.mem g Q → Below T f g → ∀ i : N M, depth T g = plus (depth T f) i →
    Turn True i → ∀ x, M.mem x T.alphabet →
      M.mem (snoc g (depth T g) x) R → M.mem (snoc g (depth T g) x) Q

theorem opponentD (T : Tree M) (v : V C a) (w : V C b) (u : V C c) :
    D C (fun t => OpponentAll T (a t) (b t) (c t)) := by
  let g := V.last C
  let i := Num.norm (V.last C.up)
  let x := V.last C.up.up
  let e := snocD g.up.up (depthD T g.up.up) x
  apply D.all; apply D.imp (g.mem u.up); apply D.imp (belowD T v.up g)
  apply D.allN
  apply D.imp ((depthD T g.up).eq ((depthD T v.up.up).add i))
  apply D.imp (turnD True i); apply D.all
  exact (x.mem (V.const _)).imp ((e.mem w.up.up.up).imp (e.mem u.up.up.up))

def Second (T : Tree M) (f R Q : M.obj) :=
  Pruned T Q ∧ M.mem f Q ∧ M.sub Q (residual T R f) ∧ OpponentAll T f R Q

theorem secondD (T : Tree M) (v : V C a) (w : V C b) (u : V C c) :
    D C (fun t => Second T (a t) (b t) (c t)) :=
  (prunedD T u).and ((v.mem u).and ((Reach.subD u (resD T w v)).and
    (opponentD T v w u)))

theorem full_second (r : Pruned T R) (v : M.mem f R) :
    Second T f R (residual T R f) := by
  refine ⟨r.res v,res_self v r,fun _ t => t,?_⟩
  intro g u a _ _ _ x w t
  have h := r.sub _ (res_sub T R f _ u)
  exact (mem_res _ _ _ _).mpr ⟨t,.inl (a.transitive (child h w) (r.sub _ t))⟩

theorem second_own (w : Second T f R Q) (v : M.mem g Q) (_b : Below T f g)
    (_l : depth T g = plus (depth T f) n) (_e : Turn False n) :
    ∃ x, M.mem x T.alphabet ∧ M.mem (snoc g (depth T g) x) Q :=
  w.1.nextMove g v

theorem second_opponent (w : Second T f R Q) (v : M.mem g Q) (b : Below T f g)
    (l : depth T g = plus (depth T f) n) (e : Turn True n)
    (a : M.mem x T.alphabet) :
    M.mem (snoc g (depth T g) x) Q ↔ M.mem (snoc g (depth T g) x) R :=
  ⟨fun h => res_sub _ _ _ _ (w.2.2.1 _ h),w.2.2.2 _ v b _ l e x a⟩

theorem second_root (w : Second T f R Q) (a : M.mem x T.alphabet) :
    M.mem (snoc f (depth T f) x) Q ↔ M.mem (snoc f (depth T f) x) R :=
  second_opponent w w.2.1 (same (w.1.sub _ w.2.1)) (p0 _).symm
    (by rw [← ev0,turn_even]; trivial) a

theorem confined (u : M.sub Q (residual T R f)) :
    residual T Q f = Q := by
  apply M.ext; intro g
  rw [mem_res]
  exact ⟨And.left,fun a => ⟨a,((mem_res _ _ _ _).mp (u g a)).2⟩⟩

end IU8111DC.TreeGame.Challenge
