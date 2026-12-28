import QuotientStages1636
import RelativeCode1636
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

open Palette (pair_of val2)

theorem tables (a : Adec V) : Tables V.toSets := by
  obtain ⟨_,B,F,b,m,w⟩ := a
  refine ⟨B,F,b,m,?_⟩
  intro H h
  obtain ⟨l,r,u,t,v⟩ := w H h
  refine ⟨l,r,u,t,?_⟩
  intro i j hi hj
  have e := v _ _ hi hj
  unfold val2 at e
  rw [ev_map m (pair_of b (ev_mem u hi) (ev_mem t hj)),ev_map h (pair_of b hi hj),
    ev_map u hi,ev_map t hj] at e
  exact e.symm

theorem ladders (w : ClubGuess V D) : Ladders V.toSets := by
  refine ⟨D,w.1,?_,?_⟩
  · intro L h
    obtain ⟨⟨m,r⟩,t⟩ := w.2.1 _ h
    refine ⟨m,fun i hi => ?_⟩
    rw [←ev_map m hi]
    refine ⟨t _ hi,fun j hj => ?_⟩
    rw [←ev_map m ((inf_one V).1.1.1 _ hi _ hj)]
    exact r _ hi _ hj
  intro C c
  obtain ⟨L,h,t⟩ := w.2.2 C c
  refine ⟨L,h,fun i hi => ?_⟩
  rw [←ev_map (w.2.1 _ h).1.1 hi]
  exact t _ hi

theorem NamedStages.realizes (w : NamedStages) :
    ∃ M : ZFCModel.{0}, IU16410.CountableModel M ∧ Core M.toSets := by
  obtain ⟨M,n,T,D,t,a,y,_,l⟩ := w.quotient
  exact ⟨M,n,⟨T,t⟩,tables a,ladders l,y⟩

/-- Bare finite-tableau consistency of the arithmetic, both combinatorial
hypotheses and the Fσ decoder, all in one and the same theory. -/
theorem con_core (h : Syntax.Con Syntax.ordinary) :
    Syntax.Con (Syntax.withSentence coreCode.test) := by
  obtain ⟨M,_,u⟩ := (named_stages h).realizes
  exact (Syntax.con_sentence coreCode).mpr ⟨M,u⟩

theorem relative_core (h : Syntax.Con Syntax.ordinary) :
    NamedStages ∧ Syntax.Con (Syntax.withSentence coreCode.test) :=
  ⟨named_stages h,con_core h⟩

end IU1636.Relative
