import ChartCut874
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

variable {E D P K O a μ : B.obj}
open IU.SmallTests.DMeasure
include z

theorem closed_rows (r : Rows B I e k) (hc : maps B.toSets B.omega B.two C)
    (hz : maps B.toSets I C Z) (ck : Closed K C B.omega) :
    ∃ U, OpenEvent B.toSets C I U ∧ ∀ x, B.mem x U ↔
      B.mem x Z ∧ ¬ B.mem (gather k I e B.omega B.omega x) K := by
  obtain ⟨_,O,o,h⟩ := ck
  obtain ⟨U,u⟩ := sep Z (((dgather k I e B.omega B.omega (V.root B)).mem (V.const K)).neg)
  refine ⟨U,?_,u⟩
  intro x hx
  obtain ⟨p,q⟩ := (u x).mp hx
  have gx := (hz x).mp p
  have cx := (hc _).mpr (gather_value z r (allBlocks _) hc gx).1
  obtain ⟨s,⟨b,m,_,hm,sv⟩,ss,a⟩ := h.2 _ ((o _).mpr ⟨cx,q⟩)
  let n : N B := ⟨m,hm⟩
  refine ⟨gx,m,hm,?_⟩
  intro y gy f
  have cy := (hc _).mpr (gather_value z r (allBlocks _) hc gy).1
  have d := (gather_cut z r hc gx gy n).mp f
  refine (u y).mpr ⟨(hz _).mpr gy,((o _).mp (a _ cy ?_)).2⟩
  intro t ht
  obtain ⟨i,j,w,g⟩ := sv.1.1 _ ht
  let i' : N B := ⟨i,z.omega_trans _ n.ok i w⟩
  have t' : B.mem i (times k n).v := tll (a:=i') (b:=n) w (wide r.pos n)
  have j' := z.app_eq ((hc _).mp cx) (sm_get.mp (show IU.SmallTests.Get _ i j from ⟨_,g,ss t ht⟩))
  rw [sm_eq g,← j',d _ t']
  exact (((hc _).mp cy).2 _ (z.omega_trans _ n.ok _ w)).2

theorem space_positive (h : IU.SmallTests.Probability μ C B.omega) :
    ¬ IU.SmallTests.NullBorel μ C C B.omega := by
  obtain ⟨_,_,f,_,_,p,_⟩ := h
  obtain ⟨v,d,q⟩ := p B.empty B.one
    ⟨z.infinity.1.1,z.infinity.1.2 _ z.infinity.1.1,⟨_,z.one_mem⟩⟩ z.one_mem
  rintro ⟨_,r,t,w⟩
  obtain rfl := f.2.2 _ _ _ d t
  obtain ⟨_,_,m⟩ := q
  exact w _ m

theorem space_closed (C : B.obj) : Closed C C B.omega := by
  refine ⟨fun _ => id,B.empty,?_,fun x t => False.elim (z.empty_spec x t),?_⟩
  · intro x
    exact iff_of_false (z.empty_spec _) (fun h => h.2 h.1)
  · exact fun x t => False.elim (z.empty_spec x t)

#print axioms closed_rows
#print axioms space_positive
#print axioms space_closed
end IU874.Link
