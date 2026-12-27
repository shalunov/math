import S8111Switch

/-! The internal set of compatible original histories through f, using the literal finite Obeys predicate. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Phase
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {B F G H L J P Q R U W X Y A D' a b f g h p s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


def Trace (T : Tree M) (f J h : M.obj) :=
  M.mem h T.nodes ∧ Below T f h ∧ Obeys (M:=M) True J h (depth T h).v

def traces (T : Tree M) (f J : M.obj) :=
  Chart.part M T.nodes (fun h => Below T f h ∧ Obeys (M:=M) True J h (depth T h).v)

theorem trace_iff (T : Tree M) (f J h : M.obj) :
    M.mem h (traces T f J) ↔ Trace T f J h :=
  Chart.part_spec ((belowD T (V.const f) (V.root M)).and
    (obeysD True (V.const J) (V.root M) (depthD T (V.root M)).v)) h

theorem Trace.earlier (u : Trace T f J h) (l : depth T f ≤ n) (e : n ≤ depth T h) :
    Trace T f J (cut h n) := by
  have v := initial u.1 e
  refine ⟨T.closed _ u.1 _ e,common u.2.1 v u.1 (by rw [dcut u.1 e]; exact l),?_⟩
  rw [dcut u.1 e]
  intro j b r
  have i : j < n := b
  rw [cut_get _ i,(finite_node (T:=T) u.1).cut_cut (sub_of_le e) (le_of_lt i)]
  exact u.2.2 _ (tll i e) r

theorem Trace.edge (u : Trace T f J h) (v : n < depth T h) :
    Matches T J (cut h n) (read M h n.v) ∧
    cut h (S n) = snoc (cut h n) (depth T (cut h n)) (read M h n.v) := by
  have l := dcut u.1 (le_of_lt v)
  have a := finite_node (T:=T) u.1
  have r := a.split (sub_of_le (Sle.mpr v))
  refine ⟨⟨⟨a.2 _ v,?_⟩,?_⟩,by rw [l]; exact r⟩
  · rw [l,← r]
    exact T.closed _ u.1 _ (Sle.mpr v)
  rw [l]
  exact u.2.2 n v

theorem Trace.child_iff (u : Trace T f J h) (x : M.obj) :
    Trace T f J (snoc h (depth T h) x) ↔ Matches T J h x := by
  have a := finite_node (T:=T) u.1
  constructor
  · intro e
    have b := finite_node (T:=T) e.1
    have col : Maps M (S (depth T h)).v (M.sUnion (M.pair T.alphabet (M.singleton x)))
        (snoc h (depth T h) x) := by
      apply Maps.snoc_map
      · exact ⟨a.1,fun y l => (M.union_spec _ _).mpr
          ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),a.2 y l⟩⟩
      exact (M.union_spec _ _).mpr
        ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),(M.pair_spec _ _ _).mpr (.inl rfl)⟩
    have l : depth T h < depth T (snoc h (depth T h) x) := col.domSub b _ (next (depth T h))
    have m := b.2 _ l
    rw [snoc_last] at m
    refine ⟨⟨m,e.1⟩,fun r => ?_⟩
    have j := e.2.2 _ l r
    rwa [snoc_last,a.drop_snoc m] at j
  intro e
  refine ⟨e.1.2,u.2.1.transitive (child u.1 e.1.1) e.1.2,?_⟩
  rw [next_length u.1 e.1.1]
  intro i j r
  rcases ltS.mp (show i < S (depth T h) from j) with rfl|t
  · rw [snoc_last,a.drop_snoc e.1.1]
    exact e.2 r
  have b := a.snoc_map e.1.1
  rw [snoc_old _ _ t,← b.cut_cut (sub_of_le (le_of_lt (next _))) (le_of_lt t),a.drop_snoc e.1.1]
  exact u.2.2 _ t r

theorem Policy.trace_stem (d : Policy c k s A z a Q w f B F X G t L J) : Trace T f J f :=
  ⟨d.stem.1,same d.stem.1,d.stem.2.1⟩

theorem Policy.trace_reply (d : Policy c k s A z a Q w f B F X G t L J) (u : OptionAt T f x) :
    Trace T f J (snoc f (depth T f) x) :=
  (d.trace_stem.child_iff _).mpr ⟨u,fun e => ((other_turn _).mp d.setup.odd e).elim⟩

end IU8111DC.TreeGame.Challenge.Phase
