import StripAlgebra1634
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

open Syntax.LMSW (Borel)

theorem realize_bit (z : V.Product (V.power V.omega) (V.power V.omega) Z)
    (d : Square V.toSets (V.power V.omega) Z D)
    (a : V.AtMost V.omegaTwo (V.power V.omega)) (R : V.obj) :
    ∃ L H, V.Map L V.omegaTwo (V.power V.omega) ∧ V.Map H V.omegaOne (V.power V.omega) ∧
    ∀ i j, V.mem i V.omegaTwo → V.mem j V.omegaOne →
      (V.atPair R i j ↔ V.mem V.empty (V.app D (V.ordered (V.ev L i) (V.ev H j)))) := by
  let X := V.power V.omega
  obtain ⟨I,J,m,j⟩ := inverse a
  have k : V.sub V.omegaOne V.omegaTwo := (inf_two V).1.1.1 _ V.laws.omegaTwo_spec.2.1
  obtain ⟨W,w,c⟩ := assemble V Z
    (R:=fun t _ => V.atPair R (V.ev J (π₀ V t)) (V.ev J (π₁ V t))) (by cells1634)
  obtain ⟨f,g,u,v,r⟩ := d.2 _ w
  obtain ⟨L,l,b⟩ := V.func V.omegaTwo X (fun i => V.ev f (V.ev I i))
    (by cells1634) (fun _ h => ev_mem u (ev_mem m h))
  obtain ⟨H,h,t⟩ := V.func V.omegaOne X (fun i => V.ev g (V.ev I i))
    (by cells1634) (fun _ h => ev_mem v (ev_mem m (k _ h)))
  refine ⟨_,_,l,h,?_⟩
  intro i y hi hy
  have p := ev_mem m hi
  have q := ev_mem m (k _ hy)
  have yy := pair_of z p q
  have e := c _ yy _ V.laws.infinity.1.1
  simp only [π₀_pair,π₁_pair,j _ hi,j _ (k _ hy),ev_map w yy,r _ _ p q] at e
  rw [b _ hi,t _ hy,ev_map u p,ev_map v q]
  exact e.symm

theorem signal (g : Generic s.order G) (h : o ∈ G) :
    let E := space g h
    ∃ R, ∀ i j, V.mem i V.omegaTwo → V.mem j V.omegaOne →
      (E.atPair R (inc g o i) (inc g o j) ↔ s.Signal G i j) := by
  let E := space g h
  obtain ⟨F,b,_,_⟩ := (world s.code g h).interpretation
  obtain ⟨R,r⟩ := E.defineRel E.omegaTwo E.omegaOne (fun i j => ∃ p, E.mem p (g.name F) ∧
    E.atPair p (E.ordered (val2 E (inc g o s.J) i j) (inc g o V.empty)) (inc g o V.one))
    (by cells1634)
  refine ⟨R,?_⟩
  intro i j hi hj
  have a : E.mem (inc g o i) E.omegaTwo := (inc_mem s.code g h _ _).mpr hi
  have d : E.mem (inc g o j) E.omegaOne := (inc_mem s.code g h _ _).mpr hj
  have eq : E.ordered (val2 E (inc g o s.J) (inc g o i) (inc g o j)) (inc g o V.empty) =
      inc g o (s.addr i j) := by
    unfold val2 addr
    rw [←inc_ordered s.code g h,Tail.checked_ev s.code g h (axioms g h) s.table (pair_of s.pair hi hj)]
    exact (inc_ordered s.code g h _ _).symm
  refine (r.2 _ _ a d).trans ?_
  simp only [eq]
  constructor
  · rintro ⟨p,hp,t⟩
    obtain ⟨q,hq,rfl⟩ := (b g _).mp hp
    exact ⟨_,hq,(inc_entry s.code g h _ _ _).mp t⟩
  rintro ⟨q,hq,t⟩
  exact ⟨_,(b g _).mpr ⟨q,hq,rfl⟩,(inc_entry s.code g h _ _ _).mpr t⟩

end Grid
end Strip
end
end IU1634.Native
