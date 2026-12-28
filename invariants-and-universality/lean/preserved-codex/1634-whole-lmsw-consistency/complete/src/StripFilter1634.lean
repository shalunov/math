import StripCylinders1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Strip
open Palette
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize Within Ranks rankAt ranks)
variable {e f l h n a b c : V.obj}
variable {P : Poset V} {G : Set V.obj} {o : V.obj}
open IU1634.Syntax.LMSW (Square)

variable {U I N D E M w i' j' : V.obj}
open Glass.System (assemble)
namespace Grid
variable {s : Grid V}

abbrev MatchAt (V : ZFCModel.{0}) (F x L A T : V.obj) :=
  ∀ j, V.mem j V.omegaOne → (V.atPair A x (V.ev L j) ↔ ∃ p, V.mem p F ∧ V.atPair T j p)

theorem match_iff (g : Generic s.order G) (h : o ∈ G) {F : g.Domain}
    (b : ∀ p, g.mem p F ↔ ∃ q ∈ G, inc g o q = p) (x L A : g.Domain) (T : V.obj) :
    let E := space g h
    MatchAt E F x L A (inc g o T) ↔ ∀ j, V.mem j V.omegaOne →
      (E.atPair A x (E.ev L (inc g o j)) ↔ Reads V G T j) := by
  let E := space g h
  have read (j) : (∃ p, E.mem p F ∧ E.atPair (inc g o T) (inc g o j) p) ↔ Reads V G T j := by
    constructor
    · rintro ⟨p,hp,t⟩
      obtain ⟨q,hq,rfl⟩ := (b _).mp hp
      exact ⟨_,hq,(inc_entry s.code g h _ _ _).mp t⟩
    rintro ⟨q,hq,t⟩
    exact ⟨inc g o q,(b _).mpr ⟨q,hq,rfl⟩,(inc_entry s.code g h _ _ _).mpr t⟩
  constructor
  · intro w j hj
    exact (w (inc g o j) ((inc_mem s.code g h _ _).mpr hj)).trans (read j)
  intro w j hj
  obtain ⟨k,hk,rfl⟩ := (inc_members g h V.omegaOne _).mp hj
  exact (w _ hk).trans (read _).symm

abbrev Describes (V : ZFCModel.{0}) (F x L Z B C : V.obj) :=
  ∀ A, V.mem A C ↔ V.mem A (V.power Z) ∧ ∃ T, V.mem T B ∧ MatchAt V F x L A T

theorem family (V : ZFCModel.{0}) (F x L Z B : V.obj) :
    ∃ C, Describes V F x L Z B C :=
  V.defineSet (V.power Z) (fun A => ∃ T, V.mem T B ∧ MatchAt V F x L A T) (by cells1634)

theorem closed_union (g : Generic s.order G) (h : o ∈ G) (hi : V.mem i V.omegaTwo)
    (d : s.Banks i B) {F x L Z C S : g.Domain}
    (b : ∀ p, g.mem p F ↔ ∃ q ∈ G, inc g o q = p)
    (c : Describes (space g h) F x L Z (inc g o B) C)
    (v : ∀ j, (space g h).mem j (space g h).omegaOne →
      (space g h).mem ((space g h).ordered x ((space g h).ev L j)) Z)
    (m : (space g h).Map S (space g h).omega C) :
    let E := space g h
    ∃ A, E.mem A C ∧ ∀ t, E.mem t Z → (E.mem t A ↔ ∃ n, E.mem n E.omega ∧ E.mem t (E.app S n)) := by
  let E := space g h
  obtain ⟨A,a⟩ := E.defineSet Z (fun t => ∃ n, E.mem n E.omega ∧ E.mem t (E.ev S n)) (by cells1634)
  have k (t) (ht : E.mem t Z) : E.mem t A ↔ ∃ n, E.mem n E.omega ∧ E.mem t (E.app S n) := by
    rw [a,and_iff_right ht]
    exact exists_congr fun _ => and_congr_right fun hn => by rw [ev_map m hn]
  obtain ⟨R,r⟩ := E.defineRel E.omega (inc g o B)
    (fun n T => MatchAt E F x L (E.ev S n) T) (by cells1634)
  obtain ⟨f,fm,w⟩ := select r (by
    intro n hn
    rw [ev_map m hn]
    exact ((c _).mp (m.2 _ hn).1).2)
  obtain ⟨T,t,y⟩ := sequence g h hi d fm
  refine ⟨A,(c _).mpr ⟨(E.laws.power_spec _ _).mpr fun _ e => ((a _).mp e).1,inc g o T,
    (inc_mem s.code g h _ _).mpr t,(match_iff g h b x L A T).mpr ?_⟩,k⟩
  intro j hj
  have l : E.mem (inc g o j) E.omegaOne := (inc_mem s.code g h _ _).mpr hj
  refine (k _ (v _ l)).trans (Iff.trans ?_ (y _ hj).symm)
  refine exists_congr fun n => and_congr_right fun hn => ?_
  have e := w _ hn _ l
  rw [ev_map m hn] at e
  refine e.trans ?_
  constructor
  · rintro ⟨p,hp,u⟩
    obtain ⟨q,hq,rfl⟩ := (b _).mp hp
    exact ⟨_,hq,u⟩
  rintro ⟨q,hq,u⟩
  exact ⟨_,(b _).mpr ⟨q,hq,rfl⟩,u⟩

end Grid
end Strip
end
end IU1634.Native
