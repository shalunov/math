import WeftRootChange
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

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}

theorem allows_mark (it : Iteration V P L T D₀) (m : V.mem p P) (e : early V p a)
    (h : V.mem a V.omegaTwo) :
    V.atPair T p (V.ordered a v) ↔
      ∃ q, V.mem q P ∧ early V q (V.succ a) ∧ Bank13B2.Prefix V q a p ∧ V.atPair q a v := by
  refine ⟨append_value it h m e,?_⟩
  rintro ⟨q,b,_,t,k⟩
  obtain ⟨r,_,u,rfl,l⟩ := ((it.conditions _).mp b).2 _ _ k
  exact equal_prefix u t ▸ l

theorem short_tables (it : Iteration V P L T D₀) (c : Cut V P J Q)
    (h : V.mem a V.omegaTwo) (j : V.mem a J) (o : V.Ordinal J)
    (l : Cut V P a Q₀) (r : Cut V P (V.succ a) R₀) (w : Iteration V Q L U D₀) :
    Cut V Q (V.succ a) R₀ ∧ Cross.Stage.Slice V Q₀ a U D₀ T D₀ := by
  have b : V.sub (V.succ a) J := by
    intro i m
    exact ((V.mem_succ _ _).mp m).elim (fun f => o.1 _ j _ f) (fun f => f.symm ▸ j)
  have r' : Cut V Q (V.succ a) R₀ := fun _ =>
    ⟨fun x => ⟨cut_inside r c b _ x,((r _).mp x).2⟩,fun x => (r _).mpr ⟨((c _).mp x.1).1,x.2⟩⟩
  refine ⟨r',?_,fun _ _ _ _ => Iff.rfl⟩
  intro p v k
  obtain ⟨m,e⟩ := (l _).mp k
  rw [allows_mark w (cut_inside l c (o.1 _ j) _ k) e h,allows_mark it m e h]
  exact exists_congr fun q => ⟨fun ⟨x,y,z⟩ => ⟨((c _).mp x).1,y,z⟩,
    fun ⟨x,y,z⟩ => ⟨((r' _).mp ((r _).mpr ⟨x,y⟩)).1,y,z⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
