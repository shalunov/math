import NativeRowsPower1634

/-! An internal recursion for rank-indexed families of tests. The ranks
and every partial answer set are elements of the given model. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Canvas
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}

def Recurs (V : ZFCModel.{0}) (X : V.obj) (f : V.obj → V.obj → V.obj → Prop) (S B : V.obj) :=
  ∀ i, V.mem i B → ∀ x, V.mem x X → (V.atPair S i x ↔ f S i x)

def Prior (V : ZFCModel.{0}) (X S T B : V.obj) :=
  ∀ i, V.mem i B → ∀ x, V.mem x X → (V.atPair S i x ↔ V.atPair T i x)

variable {f : V.obj → V.obj → V.obj → Prop}

theorem recursDP (h : Internal3 V f) (X : V.obj) : Internal2 V (Recurs V X f) := by
  intro W C s b i j
  apply DP.every
  apply DP.imp (DP.mem (DF.here _) j.up)
  apply DP.every
  apply DP.imp (DP.mem (DF.here _) (DF.const _ X))
  exact (DP.atPair i.up.up (DF.here _).up (DF.here _)).iff
    (h i.up.up (DF.here _).up (DF.here _))

theorem recurse (a : V.Ordinal B) (X : V.obj) (h : Internal3 V f)
    (locality : ∀ S T i, V.mem i B → Prior V X S T i → ∀ x, V.mem x X → (f S i x ↔ f T i x)) :
    ∃ S, Recurs V X f S B := by
  obtain ⟨S,m⟩ := V.defineRel B X (fun i x => ∃ T, Recurs V X f T i ∧ f T i x) (by
    apply DP.some
    exact (recursDP h X (DF.here _) (DF.here _).up.up).both
      (h (DF.here _) (DF.here _).up.up (DF.here _).up))
  have agree (T i) (hi : V.mem i B) (t : Recurs V X f T i) (s : Recurs V X f S i) :
      Prior V X S T i := by
    apply IU16410.Construct.induct (fun j => ∀ x, V.mem x X → (V.atPair S j x ↔ V.atPair T j x))
      (by slots1634) (a.2.1 _ hi)
    intro j hj ih x hx
    rw [s _ hj _ hx,t _ hj _ hx]
    exact locality _ _ _ (a.1 _ hi _ hj) ih _ hx
  refine ⟨S,?_⟩
  apply IU16410.Construct.induct (fun i => ∀ x, V.mem x X → (V.atPair S i x ↔ f S i x)) ?_ a.1
  · intro i hi ih x hx
    rw [m.2 _ _ hi hx]
    exact ⟨fun ⟨T,t,y⟩ => (locality _ _ i hi (agree T i hi t ih) _ hx).mpr y,fun y => ⟨S,ih,y⟩⟩
  apply DP.every
  apply DP.imp (DP.mem (DF.here _) (DF.const _ X))
  exact (DP.atPair (DF.const _ S) (DF.input _).up (DF.here _)).iff
    (h (DF.const _ S) (DF.input _).up (DF.here _))

theorem regular (ik : V.InfiniteCard k) (n : V.Next k K) (sub : V.sub X K) (u : V.AtMost X k) :
    ∃ z, V.mem z K ∧ V.sub X z := by
  obtain ⟨Y,b,e⟩ := fold (fun i => i.succ) ik u (fun _ h => Face.within_bound ik n (sub _ h))
  obtain ⟨z,hz,l⟩ := gap n b
  refine ⟨z,hz,?_⟩
  intro i hi
  rcases n.1.1.2.2 _ _ (sub _ hi) hz with rfl|p|p
  · exact (l ((e _).mpr ⟨_,hi,(V.mem_succ _ _).mpr (.inr rfl)⟩)).elim
  · exact p
  exact (l ((e _).mpr ⟨_,hi,(V.mem_succ _ _).mpr (.inl p)⟩)).elim
end Canvas
end
end IU1634.Native
