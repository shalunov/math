import N8111Result

/-! One absolute True reacher on the entire announced Q. The safety test starts at the reply index. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Positive
universe u
variable {M : Model.{u}}
open Classical Reachability
set_option maxHeartbeats 3000000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {B F G H J P Q R U W X a b f g h p s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


structure Region (T : Tree M) (P Q B F X G : M.obj) : Prop where
  tree : Pruned T Q
  stable : Stable tree.tree (goals tree.tree (missing T P)) True B F X G

theorem region (q : Pruned T Q) (P : M.obj) :
    ∃ B F X G, Region T P Q B F X G := by
  obtain ⟨B,F,X,G,r⟩ := attractor q.tree (goals q.tree (missing T P)) True
  exact ⟨B,F,X,G,q,r⟩

theorem Region.hit (r : Region T P Q B F X G) (v : M.mem g Q)
    (e : M.mem g (missing T P)) : M.mem g X :=
  r.stable.hit (goals_sub _ _) g ((goals_iff _ _ _).mpr ⟨v,e⟩)

def Clear (T : Tree M) (k : N M) (X g : M.obj) :=
  ∀ i : N M, reply k ≤ i → i ≤ depth T g → ¬M.mem (cut g i) X

theorem clearD (T : Tree M) (k : N M) (X : M.obj) (w : V C u) :
    D C (fun j => Clear T k X (u j)) := by
  apply D.allN
  let i := Num.norm (V.last C)
  exact ((Num.const (reply k)).le i).imp ((i.le (depthD T w.up)).imp
    ((cutD w.up i).mem (V.const X)).neg)

theorem Clear.out (e : Clear T k X g) (v : M.mem g T.nodes) (l : reply k ≤ depth T g) :
    ¬M.mem g X := by
  have a := e _ l (refl _)
  rwa [(finite_node (T:=T) v).cut_self] at a

theorem Clear.initial (e : Clear T k X g) (v : M.mem g T.nodes) (l : n ≤ depth T g) :
    Clear T k X (cut g n) := by
  intro i t h
  rw [dcut v l] at h
  rw [(finite_node (T:=T) v).cut_cut (sub_of_le l) h]
  exact e i t (ll h l)

theorem Clear.extend (e : Clear T k X g) (v : M.mem g T.nodes) (u : M.mem x T.alphabet)
    (a : ¬M.mem (snoc g (depth T g) x) X) : Clear T k X (snoc g (depth T g) x) := by
  have w := finite_node (T:=T) v
  have r := w.snoc_map u
  have len : depth T (snoc g (depth T g) x) = S (depth T g) := r.length
  intro i t h
  rw [len] at h
  rcases h with eq|l
  · rw [eq,r.cut_self]; exact a
  have m := ltS.mp l
  rw [← r.cut_cut (sub_of_le (le_of_lt (next (depth T g)))) m,w.drop_snoc u]
  exact e i t m

def defense (T : Tree M) (k : N M) (Q b X : M.obj) :=
  Chart.part M (residual T Q b) (Clear T k X)

theorem defense_iff (T : Tree M) (k : N M) (Q b X g : M.obj) :
    M.mem g (defense T k Q b X) ↔ M.mem g (residual T Q b) ∧ Clear T k X g :=
  Chart.part_spec (clearD T k X (V.root M)) g

theorem defenseD (T : Tree M) (k : N M) (Q X : M.obj) (a : V C u) :
    V C (fun j => defense T k Q (u j) X) :=
  partD (P:=fun _ => Clear T k X) (resD T (V.const Q) a) (clearD T k X (V.last C))

end IU8111DC.TreeGame.Challenge.Positive
