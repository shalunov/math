import R8111Select

/-! From each adhering path, the rank readback along its actual prefixes is definable in the given model. -/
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


def Hits (M : Model.{u}) (H p : M.obj) := ∃ n : N M, M.mem (cut p n) H

def Reaches (T : Tree M) (H : M.obj) (r : Prop) (s : M.obj) :=
  ∀ p, Path T p → Follows M r s p → Hits M H p

theorem path_child (v : Path T p) (n : N M) :
    child T (cut p n) (read M p n.v) = cut p (S n) := by
  rw [child,v.depth_eq,← v.edge]

theorem path_option (v : Path T p) (n : N M) : OptionAt T (cut p n) (read M p n.v) :=
  ⟨v.1.2 _ n.ok,show M.mem (child T (cut p n) (read M p n.v)) T.nodes from
    (path_child v n).symm ▸ v.2 (S n)⟩

theorem Stable.drop (d : Stable T H r B F X G) (l : Descending T H r X G s)
    (v : Path T p) (u : Follows M r s p) (a : M.mem (cut p n) X) (b : ¬M.mem (cut p n) H) :
    Lower M X G (cut p n) (cut p (S n)) := by
  rw [← path_child v n]
  by_cases w : Turn r n
  · rw [u n n.ok w]
    exact (l.at_turn (v.own w n.ok)).2 a b
  have t : ¬Turn r (depth T (cut p n)) := by rwa [v.depth_eq]
  exact ((d.lower a b).resolve_left (fun h => t h.1)).2 _ (path_option v n)

theorem Stable.reaches (d : Stable T H r B F X G) (l : Descending T H r X G s)
    (a : M.mem M.empty X) : Reaches T H r s := by
  intro p v u
  apply not_not.mp
  intro never
  have w (n : N M) : M.mem (cut p n) X := by
    apply D.ind (r:=fun i => M.mem (cut p i) X)
      ((cutD (V.const p) (Num.norm (V.root M))).mem (V.const X)) _ _ n
    · rw [Challenge.cut_zero]; exact a
    intro i h
    exact (d.drop l v u h (fun e => never ⟨i,e⟩)).1
  exact Reach.no_descent (f:=fun n => read M G (cut p n))
    ((V.const G).rd (cutD (V.const p) (Num.norm (V.root M))))
    (fun n => (d.drop l v u (w n) (fun e => never ⟨n,e⟩)).2)

theorem Stable.inside (d : Stable T H r B F X G) (ac : Brief824.Relative.choice M.toSets)
    (a : M.mem M.empty X) : ∃ s, Descending T H r X G s ∧ Reaches T H r s := by
  obtain ⟨s,l⟩ := d.strategy ac
  exact ⟨s,l,d.reaches l a⟩

end IU8111DC.TreeGame.Reachability
