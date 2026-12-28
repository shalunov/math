import PaletteDecoder1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Palette
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize Within Ranks rankAt ranks)
variable {e f l h n a b c : V.obj}
macro "cells1634" : tactic => `(tactic|
  repeat first | apply DP.atPair | apply DP.mem | apply DP.eq | apply DP.graph | apply DP.product
               | apply DP.equi | apply DP.both | apply DP.either | apply DP.iff | apply DP.neg
               | apply DP.imp | apply DP.some | apply DP.every | apply DP.sub | apply DP.inj
               | apply DF.here | apply DF.input | apply DF.const | apply DF.ordered | apply DF.pair
               | apply DF.ev | apply DF.succ | apply fieldDF _ false | apply fieldDF _ true
               | exact (DF.here _).up | exact (DF.input _).up 
               | exact (DF.here _).up.up | exact (DF.input _).up.up 
               | exact (DF.here _).up.up.up | exact (DF.input _).up.up.up 
               | exact (DF.here _).up.up.up.up | exact (DF.input _).up.up.up.up 
               | exact (DF.here _).up.up.up.up.up | exact (DF.input _).up.up.up.up.up 
               | exact (DF.here _).up.up.up.up.up.up | exact (DF.input _).up.up.up.up.up.up 
               | exact (DF.here _).up.up.up.up.up.up.up | exact (DF.input _).up.up.up.up.up.up.up 
               | exact (DF.here _).up.up.up.up.up.up.up.up | exact (DF.input _).up.up.up.up.up.up.up.up )
variable {I J U M : V.obj}

theorem bundle (m : ∀ f, V.mem f M ↔ V.Map f V.omega V.omegaTwo)
    (s : V.Map I M V.omegaTwo) (j : ∀ x, V.mem x M → V.ev J (V.ev I x) = x)
    (u : V.Product V.omegaTwo V.omega U) (l : V.Map L U V.omegaTwo)
    (w : V.Map W V.omegaTwo V.omegaTwo) :
    ∃ q, V.Map q V.omegaTwo V.omegaTwo ∧ ∀ x, V.mem x V.omegaTwo →
      ∀ n, V.mem n V.omega → V.ev (V.ev J (V.ev q x)) n = V.ev W (val2 V L x n) := by
  obtain ⟨R,r⟩ := V.defineRel V.omegaTwo V.omegaTwo (fun x y =>
    ∀ n, V.mem n V.omega → V.ev (V.ev J y) n = V.ev W (V.ev L (V.ordered x n))) (by cells1634)
  obtain ⟨q,qm,c⟩ := select r (by
    intro x hx
    obtain ⟨f,fm,v⟩ := V.func V.omega V.omegaTwo (fun n => V.ev W (V.ev L (V.ordered x n)))
      (by cells1634) (fun _ hn => ev_mem w (ev_mem l (pair_of u hx hn)))
    have h := (m _).mpr fm
    exact ⟨_,ev_mem s h,by rw [j _ h]; exact v⟩)
  exact ⟨_,qm,fun x hx => by rw [ev_map qm hx];exact c _ hx⟩

theorem palette_one (hp : Base V T) (b : V.Product V.omegaTwo V.omegaTwo B) :
    ∃ F, Universal V B V.omegaOne F := by
  obtain ⟨_,⟨_,ch,⟨M,m,mm⟩,_⟩,H,h⟩ := hp
  obtain ⟨I,J,s,j⟩ := inverse (IU16410.small_of_equinum mm)
  obtain ⟨C,cm,cj⟩ := sym_bound ch
  obtain ⟨U,u⟩ := V.cartesian V.omegaTwo V.omega
  obtain ⟨L,K,l,k⟩ := inverse (product_low u (inf_two V) (V.refl_bound _)
    (sub_bound (inf_sub (inf_two V))))
  let R := fun x y z => ∀ n, V.mem n V.omega →
    (V.mem n (V.ev C z) ↔ V.atPair H (V.ev (V.ev J x) n) y)
  have d : Internal3 V R := by
    intro X D x y z a g e
    apply DP.every
    apply DP.imp (DP.mem (DF.here _) (DF.const _ _))
    exact (DP.mem (DF.here _) ((DF.const _ C).ev e.up)).iff
      (DP.atPair (DF.const _ H) (((DF.const _ J).ev a.up).ev (DF.here _)) g.up)
  apply decoder b (inf_sub (inf_one V) _ V.laws.infinity.1.1) d
  intro f fm
  obtain ⟨Y,v⟩ := V.defineRel V.omegaTwo V.omegaTwo (fun t y =>
    V.mem (π₁ V (V.ev K t)) (V.ev C (val2 V f (π₀ V (V.ev K t)) y))) (by cells1634)
  obtain ⟨W,w,e⟩ := h Y
  obtain ⟨q,qm,c⟩ := bundle m s j u l w
  refine ⟨_,_,qm,w,?_⟩
  intro x y hx hy z hz
  have key (n) (hn : V.mem n V.omega) :
      V.atPair H (V.ev (V.ev J (V.ev q x)) n) (V.ev W y) ↔
        V.mem n (V.ev C (val2 V f x y)) := by
    have a := pair_of u hx hn
    have t := ev_mem l a
    rw [c x hx n hn,ev_map w hy,ev_map w t,←e _ _ t hy,v.2 _ _ t hy]
    dsimp only [val2]
    rw [k _ a,π₀_pair,π₁_pair]
  constructor
  · intro p
    have t := ev_mem fm (pair_of b hx hy)
    apply ev_inj cm cj hz t
    apply V.laws.ext
    intro n
    by_cases hn : V.mem n V.omega
    · exact (p _ hn).trans (key _ hn)
    exact iff_of_false (fun a => hn ((V.laws.power_spec _ _).mp (ev_mem cm hz) _ a))
      (fun a => hn ((V.laws.power_spec _ _).mp (ev_mem cm t) _ a))
  rintro rfl n hn
  exact (key _ hn).symm
end Palette
end
end IU1634.Native
