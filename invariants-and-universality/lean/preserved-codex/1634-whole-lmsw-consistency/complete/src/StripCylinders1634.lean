import StripRange1634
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

theorem constants (g : Generic s.order G) (d : s.Banks i B) (p : Prop) :
    ∃ T, V.mem T B ∧ ∀ j, V.mem j V.omegaOne → (p ↔ Reads V G T j) := by
  have blank : ∀ j, V.mem j V.omegaOne → ¬Reads V G V.empty j :=
    fun _ _ ⟨_,_,v⟩ => V.laws.empty_spec _ v
  have u : V.mem V.empty B := (d _).mpr
    ⟨fun _ h => (V.laws.empty_spec _ h).elim,_,V.refl_bound V.omega,
      fun _ _ _ h => (V.laws.empty_spec _ h).elim⟩
  by_cases h : p
  · obtain ⟨T,v,r⟩ := complement g d u
    exact ⟨T,v,fun j hj => iff_of_true h ((r _ hj).mpr (blank _ hj))⟩
  exact ⟨_,u,fun j hj => iff_of_false h (blank _ hj)⟩

theorem cylinders (g : Generic s.order G) (h : o ∈ G) (L : g.Domain) :
    let E := space g h
    ∃ i, V.mem i V.omegaTwo ∧ ∀ B, s.Banks i B → ∀ n, E.mem n E.omega →
      ∃ T, V.mem T B ∧ ∀ j, V.mem j V.omegaOne →
        (E.mem n (E.ev L (inc g o j)) ↔ Reads V G T j) := by
  let E := space g h
  obtain ⟨f,t⟩ := E.defineRel E.omegaOne E.omega
    (fun j n => E.mem n (E.ev L j)) (by cells1634)
  obtain ⟨U,u⟩ := V.cartesian V.omegaOne V.omega
  obtain ⟨Y,y⟩ := V.cartesian U s.C
  have a := inf_one V
  have cc : Chain s.order V.omegaOne :=
    fun _ v => IU16410.ZFCModel.trans (s.chain _ v) (sub_bound (inf_sub a))
  obtain ⟨R,r,m,e⟩ := nice_table s.code cc a (product_low u a (V.refl_bound _)
    (sub_bound (inf_sub a))) s.cond y g o f
  obtain ⟨W,w,b⟩ := s.position_set a m (by
    intro t ht
    obtain ⟨_,_,_,p,rfl⟩ := (y _).mp (r _ ht)
    rw [π₁_pair]
    exact (s.cond _).mp p)
  obtain ⟨i,hi,d⟩ := s.unused w
  refine ⟨_,hi,?_⟩
  intro B v n hn
  obtain ⟨k,hk,rfl⟩ := (inc_members g h V.omega _).mp hn
  obtain ⟨T,q⟩ := V.defineRel V.omegaOne s.C
    (fun j p => V.atPair R (V.ordered j k) p) (by cells1634)
  have l : V.sub T s.Y := fun _ t => (s.forms _).mpr (q.1 _ t)
  have quiet : s.Quiet i T := by
    refine ⟨_,V.refl_bound V.omega,?_⟩
    intro j p hj z uses
    have f := (q.2 _ _ hj ((s.cond _).mpr (valid_entry l z))).mp z
    exact (d _ hj (b _ _ f (by rw [π₁_pair];exact uses))).elim
  refine ⟨_,(v _).mpr ⟨l,quiet⟩,?_⟩
  intro j hj
  have j₀ : E.mem (inc g o j) E.omegaOne := (inc_mem s.code g h _ _).mpr hj
  refine (t.2 _ _ j₀ hn).symm.trans ?_
  unfold IU16410.Sets.atPair
  rw [←inc_ordered s.code g h]
  refine (e _ (pair_of u hj hk)).trans ?_
  exact exists_congr fun p => and_congr_right fun hp =>
    (q.2 _ _ hj ((s.cond _).mpr (g.valid _ hp))).symm

end Grid
end Strip
end
end IU1634.Native
