import H8111Histories

/-! The separated pruned arena and its exact length-preserving, prefix-preserving projection. -/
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


def size (T : Tree M) (z : M.obj) := lengthAt M (alphabet T) z

theorem sizeD (T : Tree M) (v : V C a) : Num C (fun t => size T (a t)) :=
  lengthD (V.const _) v

def histories (T : Tree M) (U : M.obj) (k : N M) :=
  Chart.part M (box M M.omega (alphabet T)) (fun z => Run T U k (size T z) z)

theorem history_iff (T : Tree M) (U : M.obj) (k : N M) (z : M.obj) :
    M.mem z (histories T U k) ↔ Run T U k (size T z) z := by
  rw [histories,Chart.part_spec (runD T U k (sizeD T (V.root M)) (V.root M))]
  exact ⟨And.right,fun e => ⟨e.1.bound (down _),e⟩⟩

theorem Run.node (e : Run T U k n z) : M.mem z (histories T U k) := by
  rw [history_iff,size,e.1.length]
  exact e

def arena (c : ClosedPayoff T U) (k : N M) : Tree M where
  alphabet := alphabet T
  nodes := histories T U k
  finite := fun _ e => ⟨_,((history_iff _ _ _ _).mp e).1⟩
  root := (run_empty T U k).node
  closed := fun _ e _ l => (((history_iff _ _ _ _).mp e).shorten l).node
  pruned := by
    intro z a
    obtain ⟨x,R,h,w⟩ := ((history_iff _ _ _ _).mp a).supply c
    exact ⟨_,h,w.node⟩

theorem arena_iff (c : ClosedPayoff T U) (k : N M) (z : M.obj) :
    M.mem z (arena c k).nodes ↔ Run T U k (depth (arena c k) z) z :=
  history_iff _ _ _ _

theorem arena_snoc (c : ClosedPayoff T U) (k : N M)
    (a : M.mem z (arena c k).nodes) (x R : M.obj) :
    let n := depth (arena c k) z
    M.mem (snoc z n (M.ordered x R)) (arena c k).nodes ↔
    M.mem x T.alphabet ∧ Rule T U k n (carried T z n) (snoc (plain z n) n x) R := by
  let n := depth (arena c k) z
  have e := (arena_iff c k z).mp a
  refine ⟨fun t => ?_,fun h => ((e.append_iff x R).mpr h).node⟩
  have b := (arena_iff c k _).mp t
  let L := M.sUnion (M.pair (alphabet T) (M.singleton (M.ordered x R)))
  have g : Maps M n.v L z :=
    ⟨e.1.1,fun y v => (M.union_spec _ _).mpr
      ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),e.1.2 y v⟩⟩
  have j : M.mem (M.ordered x R) L :=
    (M.union_spec _ _).mpr ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),
      (M.pair_spec _ _ _).mpr (.inl rfl)⟩
  have u := g.snoc_map j
  have q : depth (arena c k) (snoc z n (M.ordered x R)) = S n :=
    N.ext (M.ext _ _ fun y => ⟨b.1.domSub u y,u.domSub b.1 y⟩)
  apply (e.append_iff x R).mp
  rw [q] at b
  exact b

def projectNode (T : Tree M) (z : M.obj) := plain z (size T z)

def projectionGraph (T : Tree M) (U : M.obj) (k : N M) :=
  draw M (histories T U k) (projectNode T)

theorem projection_exact (T : Tree M) (U : M.obj) (k : N M) :
    Exact M (histories T U k) (projectNode T) (projectionGraph T U k) :=
  draw_spec _ (plainD (V.root M) (sizeD T (V.root M)))

theorem project_read (a : Run T U k n z) : read M (projectionGraph T U k) z = plain z n := by
  rw [(projection_exact T U k).get a.node,projectNode,size,a.1.length]

theorem projection (c : ClosedPayoff T U) (k : N M) :
    Projection (arena c k) T (projectionGraph T U k) := by
  refine ⟨(projection_exact T U k).maps ?_,?_,?_⟩
  · intro z h
    exact ((history_iff T U k z).mp h).projected (refl _)
  · intro z h
    have a := (arena_iff c k z).mp h
    rw [project_read a,a.length (refl _)]
  intro z h n l
  have a := (arena_iff c k z).mp h
  rw [project_read a,project_read (a.shorten l),plain_cut a.1 l]
  exact (agree_plain (z:=cut z n) (y:=z) (n:=n) (fun _ h => cut_get _ h) (refl n)).symm

theorem projected_path (c : ClosedPayoff T U) (v : Path (arena c k) p) :
    Path T (project M (projectionGraph T U k) p) := (projection c k).path v

theorem path_run (c : ClosedPayoff T U) (v : Path (arena c k) p) (n : N M) :
    Run T U k n (cut p n) := by
  have a := (arena_iff c k _).mp (v.2 n)
  rwa [v.depth_eq] at a

theorem path_prefix (c : ClosedPayoff T U) (v : Path (arena c k) p) (n : N M) :
    cut (project M (projectionGraph T U k) p) n = plain p n := by
  rw [(projection c k).at_cut v,project_read (path_run c v n)]
  exact agree_plain (n:=n) (fun _ h => cut_get _ h) (refl _)

theorem path_letter (c : ClosedPayoff T U) (v : Path (arena c k) p) (n : N M) :
    read M (project M (projectionGraph T U k) p) n.v = firstObj M (read M p n.v) := by
  rw [← cut_get _ (next n),path_prefix c v,plain_get _ (next n)]

end IU8111DC.TreeGame.Challenge
