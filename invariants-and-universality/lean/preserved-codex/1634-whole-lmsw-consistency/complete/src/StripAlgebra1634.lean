import StripFilter1634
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

open Syntax.LMSW (Algebra Borel)

theorem algebra (g : Generic s.order G) (h : o ∈ G) (hi : V.mem i V.omegaTwo)
    (d : s.Banks i B) {F x L Z C X : g.Domain}
    (b : ∀ p, g.mem p F ↔ ∃ q ∈ G, inc g o q = p)
    (c : Describes (space g h) F x L Z (inc g o B) C)
    (z : (space g h).Product X X Z) (hx : (space g h).mem x X)
    (l : (space g h).Map L (space g h).omegaOne X)
    (test : ∀ n, (space g h).mem n (space g h).omega →
      ∃ T, V.mem T B ∧ ∀ j, V.mem j V.omegaOne →
        ((space g h).mem n ((space g h).ev L (inc g o j)) ↔ Reads V G T j)) :
    Algebra (carrier s.code g o) X Z C := by
  let E := space g h
  have good (j) (hj : V.mem j V.omegaOne) : E.mem (E.ev L (inc g o j)) X :=
    ev_mem l (show E.mem (inc g o j) E.omegaOne from (inc_mem s.code g h _ _).mpr hj)
  have introC (A) (a : E.sub A Z) (T) (t : V.mem T B)
      (e : ∀ j, V.mem j V.omegaOne → (E.atPair A x (E.ev L (inc g o j)) ↔ Reads V G T j)) :
      E.mem A C := (c _).mpr ⟨(E.laws.power_spec _ _).mpr a,inc g o T,
        (inc_mem s.code g h _ _).mpr t,(match_iff g h b x L A T).mpr e⟩
  refine ⟨fun _ m => ((c _).mp m).1,?_,?_,
    fun _ m => closed_union g h hi d b c (fun _ hn => pair_of z hx (ev_mem l hn)) m⟩
  · intro n hn
    obtain ⟨A,a⟩ := E.defineRel X X (fun i _ => E.mem n i) (by cells1634)
    obtain ⟨D,e⟩ := E.defineRel X X (fun _ j => E.mem n j) (by cells1634)
    obtain ⟨T,t,v⟩ := constants g d (E.mem n x)
    obtain ⟨U,u,w⟩ := test _ hn
    exact ⟨⟨A,introC A (fun _ p => (z _).mpr (a.1 _ p)) _ t
      (fun _ hj => (a.2 _ _ hx (good _ hj)).trans (v _ hj)),a.2⟩,
      D,introC D (fun _ p => (z _).mpr (e.1 _ p)) _ u
      (fun _ hj => (e.2 _ _ hx (good _ hj)).trans (w _ hj)),e.2⟩
  intro A ha
  obtain ⟨_,T,t,j⟩ := (c _).mp ha
  obtain ⟨T',t',rfl⟩ := (inc_members g h B _).mp t
  obtain ⟨U,u,w⟩ := complement g d t'
  obtain ⟨D,p⟩ := E.defineSet Z (fun y => ¬E.mem y A) (by cells1634)
  have m (t) (ht : E.mem t Z) : E.mem t D ↔ ¬E.mem t A := (p _).trans (and_iff_right ht)
  refine ⟨D,introC _ (fun _ y => ((p _).mp y).1) _ u ?_,m⟩
  intro k hk
  exact (m _ (pair_of z hx (good _ hk))).trans
    ((not_congr ((match_iff g h b _ _ _ _).mp j k hk)).trans (w _ hk).symm)

end Grid
end Strip
end
end IU1634.Native
