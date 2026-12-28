import WeftJoin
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
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}

def fixedEdges (V : ZFCModel.{0}) (A L K π z x i j : V.obj) :=
  V.mem i A ∧ ((V.mem j A ∧ V.atPair L i j) ∨ (j = A ∧ pinned V π K z x i))

def fixedInputs (V : ZFCModel.{0}) (A K π o i j : V.obj) :=
  V.mem i A ∧ rowLink V π K o i j

def SectionData (V : ZFCModel.{0}) (A L K π x L' K' : V.obj) :=
  V.Rel (V.succ A) (V.succ A) L' (fixedEdges V A L K π V.empty x) ∧
    V.Rel (V.succ A) V.omega K' (fixedInputs V A K π V.one)

theorem fixed_data (V : ZFCModel.{0}) (A L K π x : V.obj) :
    ∃ L' K', SectionData V A L K π x L' K' := by
  obtain ⟨L',h⟩ := V.relate (V.succ A) (V.succ A)
    (push A (push L (push K (push π (push V.empty (V.env x))))))
    (fun s => fixedEdges V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) (s 1))
    (by unfold fixedEdges pinned rowLink Address; int16410)
  obtain ⟨K',m⟩ := V.relate (V.succ A) V.omega (push A (push K (push π (V.env V.one))))
    (fun s => fixedInputs V (s 2) (s 3) (s 4) (s 5) (s 0) (s 1))
    (by unfold fixedInputs rowLink Address; int16410)
  exact ⟨L',K',h,m⟩

theorem succ_small (u : Count V A) : Count V (V.succ A) := by
  obtain ⟨Y,b,c⟩ := count_union u (single_count V A)
  exact trans (sub_bound (fun i h => (c _).mpr (((V.mem_succ _ _).mp h).imp_right
    (fun e => (V.laws.pair_spec _ _ _).mpr (.inl e))))) b

theorem section_rank (a : Circuit V A L R f) (h : SectionData V A L K π x L' K') :
    ∃ R' f', Circuit V (V.succ A) L' R' f' := by
  have b : ¬ ∃ t, Branch V (V.succ A) L' t := by
    rintro ⟨t,m,u⟩
    have e (i) (j : V.mem i V.omega) :=
      (h.1.2 _ _ (m.2 _ j).1 (m.2 _ (V.laws.infinity.1.2 _ j)).1).mp (u i j)
    refine excludes (T := A) (E := L) a.2 (b := t) ⟨⟨m.1,fun i l => ⟨(e i l).1,(m.2 _ l).2⟩⟩,?_⟩
    intro i l
    rcases (e i l).2 with y|y
    · exact y.2
    have p := (e _ (V.laws.infinity.1.2 _ l)).1
    exact (not_self (V := V) (y.1 ▸ p : V.mem A A)).elim
  obtain ⟨R',f',l⟩ := (ranking V _ _).mp b
  exact ⟨R',f',succ_small a.1,l⟩

end IU13B2.Dyadic.InternalTree.Loom
