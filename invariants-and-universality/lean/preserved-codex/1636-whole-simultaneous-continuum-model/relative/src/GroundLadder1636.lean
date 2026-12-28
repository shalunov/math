import ProjectedSeal1636
import TailSquare1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}

def Closes (V : ZFCModel.{0}) (f l : V.obj) :=
  ∀ i, V.mem i V.omegaOne → ∀ x, V.mem x (V.ev l i) → V.mem (V.ev f x) (V.ev l i)

structure Guesses (V : ZFCModel.{0}) (D : V.obj) : Prop where
  size : V.AtMost D V.omegaTwo
  shape : ∀ l, V.mem l D → Ladder V l
  guesses : ∀ f, V.Map f V.omegaTwo V.omegaTwo → ∃ l, V.mem l D ∧ Closes V f l

theorem ground_ladders (v : Scale V) :
    ∃ D, V.AtMost D V.omegaTwo ∧ ∀ l, V.mem l D ↔ Ladder V l := by
  obtain ⟨F,f⟩ := V.map_space V.omegaOne V.omegaTwo
  obtain ⟨T,d⟩ := V.cartesian V.omegaOne V.omegaTwo
  have i := inf_two V
  have l := product_low d i (sub_bound (i.1.1.1 _ V.laws.omegaTwo_spec.2.1)) (V.refl_bound _)
  have s : V.AtMost F V.omegaTwo := by
    apply small_sets (inf_one V) (IU16410.ZFCModel.trans l (sym_bound v.second)) _ i
      (IU16410.small_of_equinum v.second)
    intro t ht
    have m := (f _).mp ht
    refine ⟨?_,graph_size m⟩
    intro z hz
    obtain ⟨j,hj,rfl⟩ := m.1 _ hz
    exact (d _).mpr ⟨_,_,hj,(m.2 _ hj).1,rfl⟩
  obtain ⟨D,r⟩ := V.defineSet F (Ladder V) (by unfold Ladder Rises Limit; cells1634)
  refine ⟨_,IU16410.ZFCModel.trans (sub_bound (fun _ h => ((r _).mp h).1)) s,?_⟩
  exact fun l => ⟨fun h => ((r _).mp h).2,fun h => (r _).mpr ⟨(f _).mpr h.1.1,h⟩⟩

variable (c : Coded V P) (g : Generic P G) (h : o ∈ G) (z : (carrier c g o).ZFC)
include h
theorem inc_limit (m : Limit V t) : Limit (model c g o z) (inc g o t) := by
  obtain ⟨⟨i,hi⟩,w⟩ := m
  refine ⟨⟨inc g o i,(inc_mem c g h _ _).mpr hi⟩,?_⟩
  intro y hy
  obtain ⟨j,hj,rfl⟩ := (inc_members g h _ _).mp hy
  obtain ⟨k,hk,e⟩ := w _ hj
  exact ⟨inc g o k,(inc_mem c g h _ _).mpr hk,(inc_mem c g h _ _).mpr e⟩

theorem inc_ladder (m : Ladder V l) : Ladder (model c g o z) (inc g o l) := by
  let E := model c g o z
  have e (i) (hi : V.mem i V.omegaOne) : E.ev (inc g o l) (inc g o i) = inc g o (V.ev l i) :=
    Tail.checked_ev c g h z m.1.1 hi
  refine ⟨⟨(inc_map c g h m.1.1).1,?_⟩,?_⟩
  · intro i hi j hj
    obtain ⟨a,ha,rfl⟩ := (inc_members g h V.omegaOne _).mp hi
    obtain ⟨b,hb,rfl⟩ := (inc_members g h a _).mp hj
    change g.mem (E.ev _ _) (E.ev _ _)
    rw [e _ ha,e _ ((inf_one V).1.1.1 _ ha _ hb)]
    exact (inc_mem c g h _ _).mpr (m.1.2 _ ha _ hb)
  intro i hi
  obtain ⟨a,ha,rfl⟩ := (inc_members g h V.omegaOne _).mp hi
  change Limit E (E.ev _ _)
  rw [e _ ha]
  exact inc_limit c g h z (m.2 _ ha)

end IU1636.Relative
