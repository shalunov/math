import MartinLR.Recovery.HighTable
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
variable {X Y Z : N M → Real M} {b₀ c₀ d₀ e₀ t₀ p₀ q₀ o₀ : Fn M}
variable {o : Real M}

theorem access_call (x : Accessible o₀ X) (a : Computes o₀ f) :
    Computes o₀ (fun i => bit (X i) (f i)) := by
  simpa only [lo_cp,hi_cp] using (Computes.ap x (ident.pair a))

theorem access_verified (x : Accessible o₀ X) (a : Computes o₀ f) :
    Check o₀ (fun i => Finite.Verified (X i) (f i)) := by
  have p : Check o₀ (fun i => Finite.Verified (sample (lo i)) (hi i)) :=
    Listing.lift (Listing.sampleVerified ident.left ident.right)
  apply (p.pre ((x.cylinder a.left).pair a)).congr
  intro i
  rw [lo_cp,hi_cp]
  exact (Joint.verified_local (agreeCyl (sample_mem _))).symm

theorem access_conditioned (x : Accessible o₀ X) (a : Computes o₀ f) :
    Accessible o₀ (fun i => conditioned (f i) (X i)) := by
  let v := a.ap ident.left
  apply ((Check.lt ident.right v.left).choose (samplePC v ident.right)
    (access_call (x.pre ident.left) (ident.right.cut v.left))).cong
  intro i
  rw [conditioned_bit]

theorem access_bound {F : N M → N M → Prop}
    (p : Check o₀ (fun i => F (lo i) (hi i))) (a : Computes o₀ f) :
    Check o₀ (fun i => ∃ t, t ≤ f i ∧ F i t) :=
  (checkSome (T:=F) p a.succ).congr (fun _ => exists_congr fun _ => and_congr ltS Iff.rfl)

theorem bitReportPC (x : Accessible o₀ X) (e : N M)
    (a : Computes o₀ f) (b : Computes o₀ b₀) (m : Computes o₀ d₀) :
    Check o₀ (fun i => BitReport (X i) e (f i) (b₀ i) (d₀ i)) :=
  access_bound (F:=fun i v => Finite.Verified (X i) v ∧ Finite.Row v e (f i) (b₀ i))
    ((access_verified (x.pre ident.left) ident.right).both
      (Finite.rowPC ident.right (kon _) (a.ap ident.left) (b.ap ident.left))) m

theorem proofBitsPC (x : Accessible o₀ X) (e : N M) (r : Accessible o₀ Y)
    (n : Computes o₀ f) (m : Computes o₀ d₀) :
    Check o₀ (fun i => ProofBits (X i) e (Y i) (f i) (d₀ i)) :=
  checkEvery (T:=fun i j => BitReport (X i) e j (bit (Y i) j) (d₀ i))
    (bitReportPC (x.pre ident.left) e ident.right r (m.ap ident.left)) n

end Triangle
end MartinLR.Recovery
