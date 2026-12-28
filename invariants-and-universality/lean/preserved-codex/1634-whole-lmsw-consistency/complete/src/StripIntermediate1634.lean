import StripSignal1634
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

open Syntax.LMSW (Borel intermediate)

theorem no_borel (g : Generic s.order G) (h : o ∈ G) {Z : g.Domain}
    (z : (space g h).Product ((space g h).power (space g h).omega)
      ((space g h).power (space g h).omega) Z) :
    let E := space g h
    ¬∃ D, Square E.toSets (E.power E.omega) Z D ∧ Borel E.toSets (E.power E.omega) Z D := by
  let E := space g h
  let X := E.power E.omega
  change ¬∃ D, Square E.toSets X Z D ∧ Borel E.toSets X Z D
  rintro ⟨D,w,f⟩
  obtain ⟨R,r⟩ := signal g h
  obtain ⟨L,H,l,m,v⟩ := realize_bit z w (inject g h) R
  obtain ⟨i,hi,ch⟩ := cylinders g h H
  obtain ⟨B,d⟩ := s.banks i
  obtain ⟨F,e,_,_⟩ := (world s.code g h).interpretation
  have a : E.mem (inc g o i) E.omegaTwo := (inc_mem s.code g h _ _).mpr hi
  let x := E.ev L (inc g o i)
  obtain ⟨C,c⟩ := family E (g.name F) x H Z (inc g o B)
  have b := algebra g h hi d (e g) c z (ev_mem l a) m (ch _ d)
  obtain ⟨A,u,p⟩ := f E.empty E.laws.infinity.1.1 C b
  obtain ⟨_,T,t,q⟩ := (c _).mp u
  obtain ⟨T',t',rfl⟩ := (inc_members g h B _).mp t
  apply diagonal g hi d t'
  intro j hj
  have b' : E.mem (inc g o j) E.omegaOne := (inc_mem s.code g h _ _).mpr hj
  exact (r i j hi hj).symm.trans ((v _ _ a b').trans
    ((p _ _ (ev_mem l a) (ev_mem m b')).symm.trans ((match_iff g h (e g) x H A T').mp q _ hj)))

theorem intermediate_ending (a : Base V T) (g : Generic s.order G) (h : o ∈ G) :
    intermediate (carrier s.code g o) := by
  let E := space g h
  obtain ⟨Z,z⟩ := E.cartesian (E.power E.omega) (E.power E.omega)
  obtain ⟨r,w⟩ := abstract_square a g h z
  exact ⟨r,_,Z,rfl,z,w,no_borel g h z⟩

def Ending (V : ZFCModel.{0}) :=
  ∃ s : Grid V, ∃ G, ∃ g : Generic s.order G,
    World s.code g V.empty ∧ Preserves s.code g V.empty ∧
    (carrier s.code g V.empty).ZFC ∧ intermediate (carrier s.code g V.empty)

theorem ending (a : Base V T) : Ending V := by
  obtain ⟨s⟩ := exists_grid V
  obtain ⟨G,⟨g⟩,h⟩ := generic a.1 (P:=s.order) (zero_valid V.laws.infinity.1.1 s.X)
  exact ⟨s,_,g,world _ _ h,ccc_preserves _ _ h s.chain,axioms g h,intermediate_ending a g h⟩

theorem con_intermediate (h : Syntax.Con Syntax.ordinary) :
    Syntax.Con (Syntax.withSentence Syntax.intermediateCode.test) := by
  obtain ⟨_,_,a⟩ := ordinary_base h
  obtain ⟨s,_,g,_,_,z,v⟩ := ending a
  exact (Syntax.con_sentence Syntax.intermediateCode).mpr ⟨model _ _ _ z,v⟩

end Grid
end Strip
end
end IU1634.Native
