import MartinLR.Recovery.SignedBills
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

open Rounding FirstJump.Coding.Internal
open FirstJump.Majorants.Internal.L2 (list)
open Listing.Lottery.Shift.Energy (ind ind_mass indM point measured_in)
variable {f g : Fn M} {a e d l p q u v N₀ B : N M}
variable {L Q₀ : Γ → N M}
open Signed
variable {H : N M → Real M → N M → Fn M} {m₀ : N M}

open Listing.Lottery.Shift
variable {h : Real M}

def FiniteControl (H : N M → Real M → N M → Fn M) (h : Real M) :=
  ∀ d x r, FiniteSum H (vd (strong H) d x r) h

def Charges (H : N M → Real M → N M → Fn M) (h : Real M)
    (r s : Real M) (d n j : N M) :=
  ∀ k g, Triangle.Matches s k g →
    Thin (Triangle.SubgraphTrial r k g (EarlyBill H d h n)) (S j) ∧
    ∀ l, Thin (Triangle.SubgraphTrial r k g (DeltaBill H h (plus d l))) (plus (S j) (S l))

theorem charges (ad : AD M) (a : GridDef H)
    (b : Triangle.Strip i r) (c : Triangle.Strip i s) (l : MartinLof x s) (e : r ≠ s) :
    ∃ L, ∀ j d, plus L j ≤ d → ∀ h, FiniteControl H h →
      (∀ u, d ≤ u → Controlled H u h) → Later fun n => Charges H h r s d n j := by
  obtain ⟨D,t⟩ := Triangle.uniform_ticket ad b c l e
  refine ⟨S (S (S D)),fun j d w h v u => ?_⟩
  apply (early_price ad a d (v d) (plus D (S j))).map
  intro n p k g m
  refine ⟨t _ _ p k g m,fun z => t _ _ (deltaBill_price ad a (u _ (leP ..)) ?_) k g m⟩
  rw [sp,sp,sp] at w
  rw [←add_assoc,ps,ps,sp,←sp,←sp,←sp]
  exact monoL _ w

def EnvelopeBill (H : N M → Real M → N M → Fn M) (h : Real M) (d n : N M)
    (z : Real M) :=
  EarlyBill H d h n z ∨ ∃ l, DeltaBill H h (plus d l) z

theorem envelope (ad : AD M) (a : GridDef H) (p : FiniteControl H h)
    (q : ∀ u, d ≤ u → Controlled H u h) (w : S (S (S j)) ≤ d) :
    Later fun n => Thin (EnvelopeBill H h d n) j := by
  have c : ChoiceDef M (fun l => DeltaBill H h (plus d l)) :=
    fun l z => deltaBillD a h ((Num.const d).add l) z
  have f (l : N M) : Thin (DeltaBill H h (plus d l)) (plus (S j) (S l)) := by
    apply deltaBill_price ad a (q _ (leP ..))
    rw [ps,sp,←sp,←sp,←sp]
    exact monoL _ w
  exact (early_price ad a d (p d) (S j)).map (fun _ u => u.either (thin_sum ad c f))

theorem envelope_price (ad : AD M) (a : GridDef H)
    (b : Triangle.Strip i r) (c : Triangle.Strip i s) (l : MartinLof x s) (e : r ≠ s) :
    ∃ L, ∀ j d, plus L j ≤ d → ∀ h, FiniteControl H h →
      (∀ u, d ≤ u → Controlled H u h) → Later fun n => ∀ k g, Triangle.Matches s k g →
        Thin (Triangle.SubgraphTrial r k g (EnvelopeBill H h d n)) j := by
  obtain ⟨D,t⟩ := Triangle.uniform_ticket ad b c l e
  refine ⟨S (S (S D)),fun j d w h v u => ?_⟩
  rw [sp,sp,sp] at w
  exact (envelope ad a v u w).map (fun _ p => t _ _ p)

end MartinLR.Recovery.Hidden
