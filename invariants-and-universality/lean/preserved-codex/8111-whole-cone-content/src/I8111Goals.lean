import I8111Global

/-! The False player's auxiliary open target uses exactly the actual arena replies through the first challenge. Any certifying answer retaining the ambient cone suffices. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.One
universe u
variable {M : Model.{u}}
open Classical Phase Reachability
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T : Tree M} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}
variable {E K V' Z : M.obj}


def Response (T : Tree M) (P : M.obj) (k : N M) (E y : M.obj) :=
  Run T P k (finish k) y ∧ read M y (reply k).v = read M E (cut y (reply k))

def Cert (T : Tree M) (P : M.obj) (k : N M) (E b y : M.obj) :=
  Response T P k E y ∧ Below T (plain y (finish k)) b ∧
    carried T y (finish k) = residual T T.nodes b

def goal (T : Tree M) (P : M.obj) (k : N M) (E : M.obj) :=
  Chart.part M T.nodes (fun b => ∃ y, Cert T P k E b y)

theorem responseD (T : Tree M) (P : M.obj) (k : N M) (a : V C u) (b : V C v) :
    D C (fun i => Response T P k (u i) (v i)) :=
  (runD T P k (Num.const _) b).and
    ((b.rd (V.const _)).eq (a.rd (cutD b (Num.const _))))

theorem certD (T : Tree M) (P : M.obj) (k : N M) (a : V C u) (b : V C v) (q : V C d) :
    D C (fun i => Cert T P k (u i) (v i) (d i)) :=
  (responseD T P k a q).and ((belowD T (plainD q (Num.const _)) b).and
    ((carriedD T q (Num.const _)).eq (resD T (V.const _) b)))

theorem goalD (T : Tree M) (P : M.obj) (k : N M) (a : V C u) :
    V C (fun i => goal T P k (u i)) := by
  apply partD (P:=fun i b => ∃ y, Cert T P k (u i) b y) (V.const _)
  apply D.ex
  exact certD T P k a.up.up (V.last C).up (V.last _)

theorem goal_iff (T : Tree M) (P : M.obj) (k : N M) (E b : M.obj) :
    M.mem b (goal T P k E) ↔ M.mem b T.nodes ∧ ∃ y, Cert T P k E b y := by
  apply Chart.part_spec (P:=fun b => ∃ y, Cert T P k E b y)
  apply D.ex
  exact certD T P k (V.const _) (V.root M).up (V.last _)

def Better (T : Tree M) (P : M.obj) (k : N M) (K E b y : M.obj) :=
  Cert T P k E b y ∧ ∀ z, Cert T P k E b z → ¬M.mem (read M K z) (read M K y)

def chosen (T : Tree M) (P : M.obj) (k : N M) (K E b : M.obj) :=
  pick M.empty (Better T P k K E b)

def Index (T : Tree M) (P : M.obj) (k : N M) (K : M.obj) :=
  ∃ α, M.Ordinal α ∧ M.Map K (histories T P k) α ∧ M.InjOn K (histories T P k)

theorem chosenD (T : Tree M) (P : M.obj) (k : N M) (K : M.obj) (a : V C u) (b : V C v) :
    V C (fun i => chosen T P k K (u i) (v i)) := by
  apply V.pick (r:=fun i => Better T P k K (u i) (v i)) (V.const _)
  apply D.and (certD T P k a.up b.up (V.last C))
  apply D.all
  exact (certD T P k a.up.up b.up.up (V.last C.up)).imp
    ((((V.const K).rd (V.last C.up)).mem ((V.const K).rd (V.last C).up)).neg)

theorem chosen_cert (o : Index T P k K) (g : M.mem b (goal T P k E)) :
    Cert T P k E b (chosen T P k K E b) := by
  obtain ⟨α,r,l,j⟩ := o
  obtain ⟨Y,h⟩ := sep (histories T P k) (certD T P k (V.const E) (V.const b) (V.root M))
  have e (y) : M.mem y Y ↔ Cert T P k E b y :=
    (h y).trans ⟨And.right,fun u => ⟨u.1.1.node,u⟩⟩
  obtain ⟨R,t⟩ := replace Y ((V.const K).rd (V.root M))
  obtain ⟨x,v⟩ := ((goal_iff _ _ _ _ _).mp g).2
  have u := (t _).mpr ⟨x,(e x).mpr v,rfl⟩
  obtain ⟨w,m,d⟩ := M.foundation R (fun h => M.empty_spec _ (h ▸ u))
  obtain ⟨z,q,rfl⟩ := (t w).mp m
  have c := (e z).mp q
  have y : Better T P k K E b z :=
    ⟨c,fun t' s p => d _ p ((t _).mpr ⟨_,(e t').mpr s,rfl⟩)⟩
  have unique (t) (a : Better T P k K E b t) : t = z := by
    have key (x) (m : M.mem x (histories T P k)) : M.mem (read M K x) α := by
      rw [map_read l m]; exact (l.2 _ m).1
    rcases r.2.2 _ _ (key t a.1.1.1.node) (key z c.1.1.node) with p|p|p
    · rw [map_read l a.1.1.1.node,map_read l c.1.1.node] at p
      exact j _ _ a.1.1.1.node c.1.1.node p
    · exact (y.2 t a.1 p).elim
    exact (a.2 z c p).elim
  rw [chosen,pick_spec y unique]
  exact c

end IU8111DC.TreeGame.Challenge.One
