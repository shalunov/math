import WeftNames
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

def description (V : ZFCModel.{0}) (A L K i : V.obj) :=
  V.ordered (V.ordered A L) (V.ordered K i)

def testPoint (V : ZFCModel.{0}) (u t : V.obj) :=
  ∃ A L K i, u = description V A L K i ∧ Lit V A L K t i

def constraints (V : ZFCModel.{0}) (D : V.obj) :=
  ∀ u, V.mem u D → ∃ A L K i R f,
    u = description V A L K i ∧ V.mem i A ∧ Circuit V A L R f

def fits (V : ZFCModel.{0}) (D t : V.obj) :=
  V.mem t (C V) ∧ ∀ u, V.mem u D → testPoint V u t

theorem describe_point (V : ZFCModel.{0}) (A L K i t : V.obj) :
    testPoint V (description V A L K i) t ↔ Lit V A L K t i := by
  refine ⟨?_,fun j => ⟨A,L,K,i,rfl,j⟩⟩
  rintro ⟨B,H,T,n,c,d⟩
  obtain ⟨u,v⟩ := ordered_inj (M := V) c
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) u
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) v
  exact d

theorem test_event (h : constraints V D) (u₀ : V.mem u D) : Event V (testPoint V u) := by
  obtain ⟨A,L,K,i,R,f,rfl,b,w⟩ := h _ u₀
  obtain ⟨B,c,t⟩ := borel_circuit w K b
  exact ⟨B,c,fun y j => (t y j).trans (describe_point V A L K i y).symm⟩

theorem constraints_up (h : constraints V D) (j : Inclusion V E) : constraints E (j.j D) := by
  intro u m
  obtain ⟨x,p,rfl⟩ := (j.members _ _).mp m
  obtain ⟨A,L,K,i,R,f,rfl,b,w⟩ := h _ p
  refine ⟨_,_,j.j K,_,_,_,?_,(j.mem _ _).mpr b,w.up j⟩
  simp only [description,j.ordered]

theorem point_absolute (h : constraints V D) (m : V.mem u D) (j : Inclusion V E) (t : V.obj) :
    testPoint E (j.j u) (j.j t) ↔ testPoint V u t := by
  obtain ⟨A,L,K,i,R,f,rfl,b,w⟩ := h _ m
  have q : j.j (description V A L K i) = description E (j.j A) (j.j L) (j.j K) (j.j i) := by
    simp only [description,j.ordered]
  rw [q,describe_point,describe_point,lit_absolute w j b]

theorem fits_absolute (h : constraints V D) (j : Inclusion V E) (t : V.obj) :
    fits E (j.j D) (j.j t) ↔ fits V D t := by
  constructor
  · intro a
    refine ⟨(V.laws.power_spec _ _).mpr ?_,fun u m =>
      (point_absolute h m j t).mp (a.2 _ ((j.mem _ _).mpr m))⟩
    intro u m
    apply (j.mem _ _).mp
    rw [j.natural]
    exact (E.laws.power_spec _ _).mp a.1 _ ((j.mem _ _).mpr m)
  intro a
  refine ⟨old_real j a.1,?_⟩
  intro y m
  obtain ⟨x,w,rfl⟩ := (j.members _ _).mp m
  exact (point_absolute h w j t).mpr (a.2 _ w)

end IU13B2.Dyadic.InternalTree.Loom
