import B2RelativeTicket
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}



variable {C₁ C₂ : V.obj → (Nat → V.obj) → Prop}
variable {C₃ : V.obj → (Nat → V.obj) → V.obj → Prop}

theorem relativeTicket.inside (a : Nat)
    (p : relativeTicket V (fun u s => C₃ u (fun i => s (i+1)) (s 0))) :
    relativeTicket V (fun u s => ∀ x, V.mem x (s a) → C₃ u s x) := by
  obtain ⟨f,h⟩ := p
  refine ⟨.all (.imp (.mem 0 (a+1)) f),fun u t s m => ?_⟩
  rw [sharpClassSat]
  have l (x) (xu : V.mem x u) := h u t (push x s) (by rintro (_|k); exact xu; exact m k)
  constructor
  · exact fun w x b => (l x (t _ (m a) _ b)).mp (by
      have q := w x (t _ (m a) _ b)
      rw [sharpClassSat,sharpClassSat] at q
      exact q b)
  intro w x b
  rw [sharpClassSat,sharpClassSat]
  exact fun r => (l x b).mpr (w x r)

theorem relativeTicket.hit (a : Nat)
    (p : relativeTicket V (fun u s => C₃ u (fun i => s (i+1)) (s 0))) :
    relativeTicket V (fun u s => ∃ x, V.mem x (s a) ∧ C₃ u s x) := by
  have z := relativeTicket.inside a (C₃ := fun u s x => ¬ C₃ u s x) p.neg
  exact z.neg.congr (by intro u s; simp)

theorem relativeTicket.mem (V : ZFCModel.{0}) (a b : Nat) :
    relativeTicket V (fun _ s => V.mem (s a) (s b)) :=
  relativeTicket.bounded (.mem a b) (fun _ _ => by rw [SharpBoundedFormula.sat])

theorem relativeTicket.eq (V : ZFCModel.{0}) (a b : Nat) :
    relativeTicket V (fun _ s => s a = s b) :=
  relativeTicket.bounded (.eq a b) (fun _ _ => by rw [SharpBoundedFormula.sat])

theorem relativeTicket.sub (V : ZFCModel.{0}) (a b : Nat) :
    relativeTicket V (fun _ s => V.sub (s a) (s b)) :=
  relativeTicket.bounded (sharpBSub a b) (fun _ _ => by rw [sharpBSub,SharpBoundedFormula.sat]; rfl)

theorem relativeTicket.succ (V : ZFCModel.{0}) (a b : Nat) :
    relativeTicket V (fun _ s => s a = V.succ (s b)) :=
  relativeTicket.bounded (sharpBSucc a b) (fun _ _ => by rw [sharp_bsucc_sat])

theorem relativeTicket.pair (V : ZFCModel.{0}) (a b c : Nat) :
    relativeTicket V (fun _ s => s a = V.ordered (s b) (s c)) :=
  relativeTicket.bounded (sharpBOrdered a b c) (fun _ _ => by rw [sharp_bordered_sat])

theorem relativeTicket.atPair (V : ZFCModel.{0}) (a b c : Nat) :
    relativeTicket V (fun _ s => V.atPair (s a) (s b) (s c)) :=
  relativeTicket.bounded (sharpBAtPair a b c) (fun _ _ => by rw [sharp_bat_pair_sat])

theorem relativeTicket.map (V : ZFCModel.{0}) (a b c : Nat) :
    relativeTicket V (fun _ s => V.Map (s a) (s b) (s c)) :=
  relativeTicket.bounded (sharpBMap a b c) (fun _ _ => by rw [sharp_bmap_sat])


end IU13B2.Dyadic.InternalTree.Loom
