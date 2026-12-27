import Degree824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M N : Sets.{u}} (h : ZF M)
variable {W E p u F G k l : M.obj} {F' G' : N.obj}

namespace LiftPlay
open Game
def signs (R : Bool → Wire M) (P : O M → Prop) (v : O M) :=
  ∀ i a, R a v i → (P i ↔ a = true)

theorem signs_iff (R : Bool → Wire M) (P : O M → Prop) (v : O M) :
    requiresAt (R true) (R false) P v ↔ signs R P v := by
  constructor
  · intro g i a u
    cases a
    · exact iff_of_false (g.2 i u) Bool.false_ne_true
    · exact iff_of_true (g.1 i u) rfl
  · exact fun g => ⟨fun i t => (g _ _ t).mpr rfl,fun i t a => Bool.false_ne_true ((g _ _ t).mp a)⟩

theorem bits_iff (W x : M.obj) (n v : O M) :
    signs (Game.bit h W) (onBit M x) (pair h n v) ↔
      Run.pattern M W (M.succ n.val) v.val x := by
  rw [Game.pattern_iff h]
  constructor
  · intro z i b
    exact (sign_rule fun a e => z i a ((bit_pair h ..).mpr ⟨b,e⟩)).symm
  · intro z i a g
    obtain ⟨b,c⟩ := (bit_pair h ..).mp g
    exact (z i b).symm.trans c

def respects (W E s x : M.obj) (side : Bool) :=
  ∀ v, signs (Game.bit h W) (onBit M x) v →
    signs (answer h W E side) (onBit M s) v

theorem respects_iff (w : works M W) {x : M.obj} (rx : real M x)
    (E s : M.obj) (side : Bool) :
    respects h W E s x side ↔ Game.follows h W E s x side := by
  constructor
  · intro z n e k g
    obtain ⟨v,nv,pv⟩ := prefix_exists h w rx (h.succ_nat n.property)
    let a : O M := ⟨_,nv⟩
    have d := (Game.pattern_iff h n a).mp pv
    have b : Run.pattern M W n.val a.val x :=
      fun i l => d ⟨i,h.lt_nat n.property l⟩ (.inl l)
    have r := z _ ((bits_iff h W x n a).mpr pv)
    refine (sign_rule ?_).trans (d n (.inr rfl))
    intro u t
    exact r _ _ ((ans_pair h ..).mpr ⟨e,t,k,(lead_iff b).mpr g,rfl⟩)
  · intro z j
    obtain ⟨n,v,rfl⟩ := decompose h j
    intro a i u t
    have d := (Game.pattern_iff h n v).mp ((bits_iff h W x n v).mp a)
    have b : Run.pattern M W n.val v.val x :=
      fun i l => d ⟨i,h.lt_nat n.property l⟩ (.inl l)
    obtain ⟨e,r,k,g,rfl⟩ := (ans_pair h ..).mp t
    exact (z n e k ((lead_iff b).mp g)).trans ((d n (.inr rfl)).symm.trans r)

theorem signs_up (j : Inner M N) {R : Bool → Wire M} {S : Bool → Wire N}
    (a : ∀ c, Layer.agrees j (R c) (S c)) (P : O N → Prop) (v : O M) :
    signs S P (Bad.up j v) ↔ signs R (fun i => P (Bad.up j i)) v := by
  constructor
  · exact fun d i u t => d _ _ ((a u v i).mpr t)
  · intro d k u t
    obtain ⟨i,rfl⟩ := Bad.onto j k
    exact d _ _ ((a u v i).mp t)

theorem respects_up (j : Inner M N) (W E : M.obj) (s x : N.obj) (side : Bool) :
    respects j.outside (j.i W) (j.i E) s x side ↔
      ∀ v, signs (Game.bit j.inside W) (fun i => onBit N x (Bad.up j i)) v →
        signs (answer j.inside W E side) (fun i => onBit N s (Bad.up j i)) v := by
  constructor
  · intro d v a
    exact (signs_up j (ans_up j W E side) _ v).mp
      (d _ ((signs_up j (bit_up j W) _ v).mpr a))
  · intro d k a
    obtain ⟨i,rfl⟩ := Bad.onto j k
    exact (signs_up j (ans_up j W E side) _ i).mpr (d i ((signs_up j (bit_up j W) _ i).mp a))
end LiftPlay

end Brief824.Degree
