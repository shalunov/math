import LoomOld
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open Fragment
theorem fixed_name (o : FragmentOps V U) (p : V.mem P U) (n : V.mem N U)
    (g : FilterOver V U P F) (z : Read.Evaluation V U F R u) (b : V.mem (V.app u N) U) :
    ∃ a, V.mem a F ∧ ∀ G S v, FilterOver V U P G → V.mem a G →
      Read.Evaluation V U G S v → V.app v N = V.app u N := by
  obtain ⟨_,_,_,w,i,j⟩ := board o p b n
  obtain ⟨a,y,h⟩ := (local_truth w g z i j).mpr rfl
  exact ⟨_,y,fun _ _ _ k m e => ((local_truth w k e i j).mp ⟨a,m,h⟩).symm⟩

theorem into_union (m : V.mem a F) : V.sub a (V.sUnion F) :=
  fun _ i => (V.laws.union_spec _ _).mpr ⟨_,m,i⟩

theorem tape_unique (r : FirstTrace.Roster V U X P) (g : FilterOver V U P F)
    (i : V.atPair (V.sUnion F) x y) (j : V.atPair (V.sUnion F) x z) : y = z := by
  obtain ⟨_,a,t⟩ := (V.laws.union_spec _ _).mp i
  obtain ⟨_,b,u⟩ := (V.laws.union_spec _ _).mp j
  obtain ⟨_,k,v,w⟩ := g.directed _ _ a b
  exact (r.ok (g.sub _ k)).2.1 _ _ _ (v _ t) (w _ u)

theorem tape_at (o : Basis V U) (r : FirstTrace.Roster V U X P) (g : FilterOver V U P F)
    (m : V.mem H U) (v : V.sub H X) (k : FiniteSet V H) :
    ∃ A, V.mem A U ∧ V.Map A H X ∧ V.sub A (V.sUnion F) := by
  obtain ⟨A,h⟩ := V.relate H X (V.env (V.sUnion F))
    (fun e => V.atPair (e 2) (e 0) (e 1)) (by int16410)
  change V.Rel H X A (V.atPair (V.sUnion F)) at h
  obtain ⟨a,t⟩ := h.map (by
    intro x i
    obtain ⟨_,e,p⟩ := local_tape r g (v _ i)
    exact ⟨_,e,p,fun _ _ u => tape_unique r g u p⟩)
  refine ⟨_,o.map m k a (fun _ i => o.transitive _ r.space _ (a.2 _ i).1),a,?_⟩
  intro x i
  obtain ⟨_,b,rfl⟩ := a.1 _ i
  exact t _ b

end IU13B2.Dyadic.InternalTree.Loom
