import Interleave874
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open IU16410 IU823FO Classical
noncomputable section
universe u
namespace IU874.Link
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ}
variable {p q : Fn B} {n : N B}
open IU862.Native.Arithmetic IU862.Native.Iteration IU882
variable {k i j m : N B}

variable {I X Y U T R C Z F W H L e x y g : B.obj}
variable (z : ZF B.toSets)

theorem at_param {f : Γ → B.obj → B.obj} (d : V A.up (fun t => f t.1 t.2)) (a : Γ) :
    V (base B) (f a) := by
  apply V.pull (r:=fun x => (a,x)) d
  intro v h
  rcases h with rfl|⟨u,_,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨u a,rfl⟩

theorem family {f : Γ → B.obj → B.obj} (X : B.obj) (d : V A.up (fun t => f t.1 t.2)) :
    V A (fun a => InternalGraph B X (f a)) := by
  apply V.spec (r:=fun a g => GraphOn B X g (f a))
  · unfold GraphOn
    apply D.all
    refine ((V.last _).mem (V.last _).up).iff ?_
    apply D.ex
    refine ((V.last _).mem (V.const _)).and ((V.last _).up.eq ((V.last _).ord ?_))
    apply V.pull (B:=A.up.up.up) (r:=fun t => (t.1.1.1,t.2)) d
    intro v h
    rcases h with rfl|⟨u,m,rfl⟩
    · exact .inl rfl
    · exact .inr ⟨_,.inr ⟨_,.inr ⟨_,m,rfl⟩,rfl⟩,rfl⟩
  · intro a t
    have h : GraphOn B X (InternalGraph B X (f a)) (f a) := internal_graph_spec (at_param d a)
    exact ⟨fun j => B.ext _ _ (fun x => (j x).trans (h x).symm),fun e => e.symm ▸ h⟩

include z
theorem table {f : B.obj → B.obj} (X Y : B.obj) (d : V (base B) f)
    (v : ∀ a, B.mem a X → B.mem (f a) Y) :
    B.Map (InternalGraph B X f) X Y ∧ ∀ a, B.mem a X → B.app (InternalGraph B X f) a = f a := by
  have j : GraphOn B X (InternalGraph B X f) f := internal_graph_spec d
  have u (a) (m : B.mem a X) : B.app (InternalGraph B X f) a = f a := by
    apply z.application _ _ _ ((j _).mpr ⟨_,m,rfl⟩)
    intro b e
    obtain ⟨i,_,w⟩ := (j _).mp e
    obtain ⟨rfl,q⟩ := op_inj (M:=B) w
    exact q
  refine ⟨⟨?_,?_⟩,u⟩
  · intro t ht
    obtain ⟨a,m,rfl⟩ := (j _).mp ht
    exact ⟨a,m,by rw [u _ m]⟩
  · intro a m
    rw [u _ m]
    exact ⟨v _ m,(j _).mpr ⟨_,m,rfl⟩⟩

#print axioms family
#print axioms table
end IU874.Link
