import IU631Reverse
open IU16410 IU823FO
noncomputable section
namespace IU631FO
universe u
open Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 7100
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {x y z : Γ → Real M} {i j k : Γ → N M}
variable {a b c d : Γ → M.obj}

namespace PairTest
open IU622F (Signal DenseAt cantor CantorDomain)
variable {U V W : N M} {R : Real M}


def SectionAt (a x : Real M) (j : N M) (y : Real M) :=
  ∃ w, Signal a j w ∧ Extends (look w 0) x ∧ Extends (look w 1) y

theorem sectionSet (a x : Real M) :
    ∃ T, ∀ j y, Test T j y ↔ SectionAt a x j y := by
  let F := fun t => ∃ (j : N M) (y : Real M), t = M.ordered j.v y.v ∧ SectionAt a x j y
  have d : D (base M) F := by
    unfold F SectionAt Signal
    repeat' first | with_reducible apply extendsD | word1
  obtain ⟨T,e⟩ := sep (bound M M.omega (M.power M.omega)) d
  refine ⟨T,fun j y => ?_⟩
  rw [Test,e]
  constructor
  · rintro ⟨_,i,x',g,k⟩
    obtain ⟨u,v⟩ := op_inj (M:=M) g
    rwa [N.ext u,Real.ext v]
  · exact fun k => ⟨insidePair j.ok ((M.power_spec _ _).mpr y.sub),j,y,rfl,k⟩

theorem fits (r : Real M) (u : N M) :
    IU622F.Fits M (cantor r) u ↔ Extends u r := by
  unfold IU622F.Fits
  rw [(IU622F.cantor_graph r).fun_eq]
  rfl

theorem vertical {a : Real M} {C : M.obj} (d : DenseAt 1 a) (hc : CantorDomain M C) :
    ∃ x T, UnarySchedule (M:=M) T ∧ ∀ y, Pass T y → Through a x y := by
  obtain ⟨g,t,_,h⟩ := IU622F.horizontal d hc 0
  have z : (0 : N M) < 1 := next _
  have cent : M.mem (read M g (0 : N M).v) C := (t.2 _ z).1
  obtain ⟨x,eq⟩ := (IU622F.graph_code hc _).mp cent
  obtain ⟨T,e⟩ := sectionSet a x
  refine ⟨x,T,⟨?_,?_⟩,fun y k j => (e j y).mp (k j)⟩
  · intro j y hy
    obtain ⟨w,s,u,v⟩ := (e _ _).mp hy
    refine ⟨lo (look w 1),fun r b => (e _ _).mpr ⟨_,s,u,?_⟩⟩
    exact fun i l => ((bitIff y r i).mpr (b _ l)).symm.trans (v i l)
  · intro j y n
    let v := tab n (bit y)
    let o := IU622F.bundle 1 (IU622F.horiz a 1 0 (cp j v)) v
    let w := IU622F.refineBox a 1 j o
    have l : IU622F.Fits M (read M g (0 : N M).v) (look w 0) := h j v 0 z
    rw [eq,fits] at l
    have pre : Pre v (look w 1) := by
      have p := (IU622F.box_spec d j o).2 _ (next 1)
      unfold o at p
      rw [IU622F.bundle_right] at p
      exact p
    let r := tape (look (look w 1))
    have rr : Extends (look w 1) r := fun i _ => tapeBit _ i
    refine ⟨r,?_,(e _ _).mpr ⟨w,(IU622F.box_spec d j o).1,l,rr⟩⟩
    intro i hi
    have a := pullPre pre rr i (by rwa [lo_tab])
    unfold v at a
    rw [look_tab (bitIn y) hi,bit_bool] at a
    exact (bitIff _ _ _).mp a.symm

theorem cantorSet (M : Model.{u}) : ∃ C, CantorDomain M C := by
  obtain ⟨C,e⟩ := replace (M.power M.omega) (FnV.graph (RV.view (V.root M)).bit)
  refine ⟨C,fun t => (e t).trans ?_⟩
  constructor
  · rintro ⟨z,_,rfl⟩
    exact IU622F.cantor_ok (view M z)
  · intro h
    let r := IU622F.realOf M t
    refine ⟨r.v,(M.power_spec _ _).mpr r.sub,?_⟩
    change t = cantor (view M r.v)
    rw [view_eq]
    exact (IU622F.cantor_real h).symm

end PairTest
end IU631FO
