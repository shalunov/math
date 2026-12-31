import MartinLR.Recovery.SelectorTable
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

namespace Triangle
open RR.Internal.Rounding RR.Internal.Cubical
variable {p q u v h l L R X Y Z B : N M}
local infixl:65 " +ₙ " => plus
local infixl:70 " *ₙ " => times

open RR.Internal.Reading RR.Internal.Listing.Lottery.Shift
variable {I J K : Γ → N M} {C : Γ → Real M}

open FirstJump.Coding.Internal (Later finite_later Binary)
variable {o R R' u' r' s' y' : Real M} {e g m : N M} {R₀ T Y : Γ → Real M}

def BitReport (X : Real M) (e i b m : N M) :=
  ∃ v, v ≤ m ∧ Finite.Verified X v ∧ Finite.Row v e i b

theorem bitReportD {E : Γ → N M} (x : RV A C) (e : Num A E) (i : Num A I) (b : Num A J)
    (m : Num A K) : D A (fun z => BitReport (C z) (E z) (I z) (J z) (K z)) := by
  apply D.exN
  let v := Num.norm (V.last A)
  exact (v.le m.up).and ((Finite.validD x.up v).and (Finite.rowD v e.up i.up b.up))

def ProofBits (X : Real M) (e : N M) (r : Real M) (n m : N M) :=
  ∀ i, i < n → BitReport X e i (bit r i) m

theorem proofBitsD (x : RV A C) (e : N M) (r : RV A R₀) (n : Num A I) (m : Num A J) :
    D A (fun z => ProofBits (C z) e (R₀ z) (I z) (J z)) := by
  apply D.allN
  let i := Num.norm (V.last A)
  exact (i.lt n.up).imp (bitReportD x.up (Num.const _) i (bitD r.up i) m.up)

theorem proofBits_later (h : Finite.Implements x e (bit r)) (n : N M) :
    Later (ProofBits x e r n) := by
  apply finite_later (P:=fun i m => BitReport x e i (bit r i) m)
  · exact fun i m => bitReportD (RV.const _) (Num.const _) i (bitD (RV.const _) i) m
  intro i _
  obtain ⟨v,t,b⟩ := (h i _).mpr rfl
  exact ⟨v,fun m u => ⟨v,u,t,b⟩⟩

theorem proofBits_local (p : ProofBits x e r n m) (a : Agree x y m) (l : m ≤ k) :
    ProofBits y e r n k := by
  intro i h
  obtain ⟨v,t,b,d⟩ := p i h
  exact ⟨v,ll t l,(Joint.verified_local (a.mono (ll (lo_le v) t))).mp b,d⟩

theorem proofBits_sound (h : Finite.Implements x e (bit r)) (p : ProofBits x e s n m) :
    Agree r s n := by
  intro i b
  obtain ⟨v,_,t,q⟩ := p i b
  exact (h i _).mp ⟨v,t,q⟩

end Triangle
end MartinLR.Recovery
