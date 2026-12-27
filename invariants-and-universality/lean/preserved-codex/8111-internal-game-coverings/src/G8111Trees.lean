import G8111Graphs

/-! Internal finite histories and pruned trees on a model set. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {C : Ctx M Γ}
variable {a b c d : Γ → M.obj} {i j : Γ → N M}
variable {A B X Y Z f g h p s x y : M.obj} {n m k : N M}


def lengthAt (M : Model.{u}) (A f : M.obj) :=
  pick (0 : N M) (fun n => Maps M n.v A f)

theorem lengthD (u : V C a) (v : V C b) :
    Num C (fun t => lengthAt M (a t) (b t)) :=
  Num.pick (r:=fun t n => Maps M n.v (a t) (b t))
    (mapsD (Num.norm (V.last C)).v u.up v.up)

theorem Maps.length (e : Maps M n.v A f) : lengthAt M A f = n :=
  pick_spec (p:=fun k : N M => Maps M k.v A f) e fun k h =>
    N.ext (M.ext k.v n.v fun x => ⟨h.domSub e x,e.domSub h x⟩)

theorem root_map (M : Model.{u}) (A : M.obj) : Maps M (0 : N M).v A M.empty :=
  ⟨fun _ => ⟨fun t => (M.empty_spec _ t).elim,fun ⟨_,t,_⟩ => (M.empty_spec _ t).elim⟩,
    fun _ t => (M.empty_spec _ t).elim⟩

def snoc (f : M.obj) (n : N M) (x : M.obj) :=
  draw M (S n).v (fun t => if t = n.v then x else read M f t)

theorem snocD (u : V C a) (r : Num C i) (v : V C b) :
    V C (fun t => snoc (a t) (i t) (b t)) :=
  drawD (F:=fun t w => if w = (i t).v then b t else read M (a t) w)
    r.s.v (V.ite ((V.last C).eq r.v.up) v.up (u.up.rd (V.last C)))

theorem snoc_spec (f : M.obj) (n : N M) (x : M.obj) :
    Exact M (S n).v (fun t => if t = n.v then x else read M f t) (snoc f n x) :=
  draw_spec _ (V.ite ((V.root M).eq (V.const _)) (V.const _) ((V.const _).rd (V.root M)))

theorem snoc_old (f x : M.obj) (e : k < n) :
    read M (snoc f n x) k.v = read M f k.v :=
  ((snoc_spec f n x).get (trans e (next n))).trans
    (ite_eq_right (fun h => ne_of_lt e (N.ext h)))

theorem snoc_last (f : M.obj) (n : N M) (x : M.obj) :
    read M (snoc f n x) n.v = x :=
  ((snoc_spec f n x).get (next n)).trans (ite_eq_left rfl)

theorem Maps.snoc_map (e : Maps M n.v A f) (v : M.mem x A) :
    Maps M (S n).v A (snoc f n x) := by
  apply (snoc_spec _ _ _).maps
  intro t h
  let j : N M := ⟨t,down (S n) _ h⟩
  change M.mem (if j.v = n.v then x else read M f j.v) A
  rcases ltS.mp (show j < S n from h) with a|a
  · rw [a,ite_eq_left rfl]; exact v
  rw [ite_eq_right (show j.v ≠ n.v from fun l => ne_of_lt a (N.ext l))]
  exact e.2 _ a

def cut (f : M.obj) (n : N M) := clip M n.v f

theorem cutD (u : V C a) (r : Num C i) :
    V C (fun t => cut (a t) (i t)) := clipD r.v u

theorem cut_get (p : M.obj) (l : k < n) : read M (cut p n) k.v = read M p k.v :=
  clip_get p l

theorem Maps.cut_self (e : Maps M n.v A f) : cut f n = f :=
  (e.clip (sub_of_le (refl _))).extN e fun _ l => cut_get f l

theorem Maps.cut_cut (e : Maps M X A f) (t : M.sub n.v X) (l : m ≤ n) :
    cut (cut f n) m = cut f m := by
  apply ((e.clip t).clip (sub_of_le l)).extN
    (e.clip (fun x u => t x (sub_of_le l x u)))
  intro i w
  exact (cut_get (cut f n) w).trans ((cut_get f (tll w l)).trans (cut_get f w).symm)

theorem Maps.split (e : Maps M X A f) (t : M.sub (S n).v X) :
    cut f (S n) = snoc (cut f n) n (read M f n.v) := by
  have u : M.sub n.v X := fun z w => t _ (sub_of_le (le_of_lt (next n)) z w)
  apply (e.clip t).extN ((e.clip u).snoc_map (e.2 _ (t _ (next n))))
  intro i l
  rw [clip_get f l]
  rcases ltS.mp l with rfl|b
  · exact (snoc_last _ _ _).symm
  exact ((snoc_old _ _ b).trans (cut_get _ b)).symm

theorem Maps.drop_snoc (e : Maps M n.v A f) (t : M.mem x A) :
    cut (snoc f n x) n = f :=
  ((e.snoc_map t).clip (sub_of_le (le_of_lt (next n)))).extN e
    fun _ l => (cut_get _ l).trans (snoc_old _ _ l)

structure Tree (M : Model.{u}) where
  alphabet : M.obj
  nodes : M.obj
  finite : ∀ f, M.mem f nodes → ∃ n : N M, Maps M n.v alphabet f
  root : M.mem M.empty nodes
  closed : ∀ f, M.mem f nodes → ∀ n, n ≤ lengthAt M alphabet f → M.mem (cut f n) nodes
  pruned : ∀ f, M.mem f nodes →
    ∃ x, M.mem x alphabet ∧ M.mem (snoc f (lengthAt M alphabet f) x) nodes

variable {T : Tree M}

def depth (T : Tree M) (f : M.obj) := lengthAt M T.alphabet f

theorem depthD (T : Tree M) (u : V C a) :
    Num C (fun t => depth T (a t)) := lengthD (V.const _) u

theorem finite_node (v : M.mem f T.nodes) : Maps M (depth T f).v T.alphabet f := by
  obtain ⟨_,e⟩ := T.finite f v
  rw [depth,e.length]; exact e

def Path (T : Tree M) (p : M.obj) :=
  Maps M M.omega T.alphabet p ∧ ∀ n : N M, M.mem (cut p n) T.nodes

theorem pathD (T : Tree M) (v : V C a) : D C (fun t => Path T (a t)) := by
  apply D.and (mapsD (V.const _) (V.const _) v)
  apply D.allN
  exact (cutD v.up (Num.norm (V.last C))).mem (V.const _)

def box (M : Model.{u}) (X A : M.obj) := M.power (M.power (M.power (M.sUnion (M.pair X A))))

def paths (T : Tree M) := Chart.part M (box M M.omega T.alphabet) (Path T)

theorem paths_iff (T : Tree M) (p : M.obj) : M.mem p (paths T) ↔ Path T p := by
  unfold paths
  rw [Chart.part_spec (pathD T (V.root M))]
  exact ⟨And.right,fun e => ⟨e.1.bound (fun _ t => t),e⟩⟩

theorem Path.depth_eq (e : Path T p) (n : N M) : depth T (cut p n) = n :=
  (e.1.clip (down n)).length

theorem Path.edge (e : Path T p) (n : N M) :
    cut p (S n) = snoc (cut p n) n (read M p n.v) := e.1.split (down _)

end IU8111DC.TreeGame
