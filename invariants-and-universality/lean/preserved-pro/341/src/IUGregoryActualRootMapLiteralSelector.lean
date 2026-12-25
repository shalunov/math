import Mathlib.Logic.Encodable.Basic
import IUGregoryActualGuardedTreeTraceStock
import IUGregoryActualBaireClosedSectionTrees

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory
open InvariantsUniversality.OpenJoining1042.GuardedTrees
open InvariantsUniversality.OpenJoining1042.RawGuard
open scoped Classical
universe u

def RootMap (S T : RootedTree) (f : Address→Address) : Prop :=
  f []=[] ∧ ∀ v w,TreeStep S.carrier v w→TreeStep T.carrier (f v) (f w)

def decodeMap (z : Baire) (w : Address) : Address :=
  (Encodable.decode (α:=Address) (z (Encodable.encode w))).getD []

def encodeRootMap (f : Address→Address) : Baire :=
  fun i=>Encodable.encode (f ((Encodable.decode (α:=Address) i).getD []))

theorem decodeMap_encodeRootMap (f : Address→Address) :
    decodeMap (encodeRootMap f)=f := by
  funext w
  simp only [decodeMap,encodeRootMap,Encodable.encodek,Option.getD_some]

theorem rootMap_from_branch (S T : RootedTree) {z : Baire} (hz : Branch T z) :
    ∃ f : Address→Address,RootMap S T f := by
  refine ⟨fun w=>finitePrefix z w.length,?_,?_⟩
  · simp [finitePrefix]
  · intro v w edge
    obtain ⟨i,rfl,_⟩ := edge
    refine ⟨z w.length,?_,hz (w++[i]).length⟩
    simp only [List.length_append,List.length_singleton,prefix_succ]

theorem rootMap_iff_guard {X : Type u} (S : RootedTree) (hS : S.Valid)
    (T : X→RootedTree) (x : X) :
    (∃ f : Address→Address,RootMap S (T x) f) ↔ Match S hS T [] [] x := by
  constructor
  · rintro ⟨f,hf⟩
    have atNode (w : Address) (acc : Acc (TreeStep S.carrier) w) :
        w∈S.carrier→f w∈(T x).carrier→Match S hS T w (f w) x := by
      induction acc with
      | intro w _ ih =>
        intro hw hfLive
        refine (match_iff S hS T hw).mpr ⟨hfLive,?_⟩
        intro i hi
        obtain ⟨j,eq,childLive⟩ := hf.2 _ _ (step_child w i hi)
        exact ⟨j,eq ▸ ih _ (step_child w i hi) hi childLive⟩
    have hRoot : f []∈(T x).carrier := hf.1.symm ▸ (T x).root
    have h := atNode [] hS S.root hRoot
    rw [hf.1] at h
    exact h
  · intro yes
    exact ⟨forward S hS T x,trace_root _ _,fun _ _ e=>forward_step S hS T yes e⟩

theorem fixed_wellFounded_rootMap_selector {X : Type u} [MeasurableSpace X]
    (S : RootedTree) (hS : S.Valid) (T : X→RootedTree)
    (nodes : ∀ w,MeasurableSet {x | w∈(T x).carrier}) :
    ∃ f : X→Baire, Measurable f ∧
      ∀ x,(∃ p : Address→Address,RootMap S (T x) p)→RootMap S (T x) (decodeMap (f x)) := by
  let f (x : X) := encodeRootMap (forward S hS T x)
  refine ⟨f,?_,?_⟩
  · apply measurable_pi_iff.mpr
    intro i
    let w : Address := (Encodable.decode (α:=Address) i).getD []
    apply measurable_to_countable
    intro x
    have eq : {y : X | f y i=f x i}={y : X | forward S hS T y w=forward S hS T x w} := by
      ext y
      change Encodable.encode (forward S hS T y w) = Encodable.encode (forward S hS T x w) ↔ _
      exact ⟨fun e => Encodable.encode_injective e, fun e => congrArg Encodable.encode e⟩
    change MeasurableSet {y : X | f y i=f x i}
    rw [eq]
    exact forward_fiber S hS T nodes w (forward S hS T x w)
  · intro x hx
    have hm := (rootMap_iff_guard S hS T x).mp hx
    change RootMap S (T x) (decodeMap (encodeRootMap (forward S hS T x)))
    rw [decodeMap_encodeRootMap]
    exact ⟨trace_root _ _,fun _ _ e=>forward_step S hS T hm e⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.rootMap_iff_guard
#print axioms InvariantsUniversality.GregoryFragment.fixed_wellFounded_rootMap_selector
