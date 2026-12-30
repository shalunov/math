import IU13BMountBankDigit
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

open RankSets
variable {θ β f h b c A' R' W' N' p' q' : M.obj}

variable {O q₀ f₀ c₀ k k' s' H' X' Y' j' φ : M.obj}


namespace Bank
open Calculus
variable {C' D' I' K' B' W₀ h' f' g' a' b' x' y' z' Z' Y₀ : M.obj}
variable {m : Nat} {p₁ p₂ q₁ q₂ : Pred M}
variable {b₀ : Book M X Y m U V K}

def Numeral (M : ZFCModel.{0}) (U V K d a : M.obj) :=
  ∃ A B, Records M U A d (fun x => x = a) ∧ Records M V B d (fun x => x = a) ∧ M.atPair K A B

theorem Book.digit (b : Book M X Y m U V K) (a : M.obj) (an : M.mem a M.omega) :
    Wrote b (Digit M a) (Digit M a) := by
  have h : 2 < m := lt_of_lt_of_le (by decide : 2 < 8) b.high
  have z (x : M.obj) : Numeral M U V K (num M 2) x ↔ Wrote b (Digit M x) (Digit M x) := by
    unfold Numeral Wrote Digit
    simp only [records_iff b.left h,records_iff b.right h]
  suffices p : ∀ j, M.mem j M.omega → Numeral M U V K (num M 2) j from (z _).mp (p _ an)
  refine M.induct (push U (push V (push K (M.env (num M 2)))))
    (fun s => Numeral M (s 1) (s 2) (s 3) (s 4) (s 0))
    (by unfold Numeral Records; sets16410) ((z _).mpr b.zero) ?_
  exact fun j w prev => (z _).mpr (b.next w ((z _).mp prev))

def Packed (M : ZFCModel.{0}) (U V K d D E : M.obj) :=
  ∃ A B, Records M U A d (fun x => M.mem x D) ∧ Records M V B d (fun x => M.mem x E) ∧
    M.atPair K A B

def Read (M : ZFCModel.{0}) (D : M.obj) : Pred M := fun _ v => M.mem (v 0) D

theorem Book.packed_iff (b : Book M X Y m U V K) :
    Packed M U V K (num M 0) D E ↔ Wrote b (Read M D) (Read M E) := by
  have h := lt_of_lt_of_le (by decide : 0 < 8) b.high
  unfold Packed Wrote Read
  simp only [records_iff b.left h,records_iff b.right h]

end Bank
end IU13B1.Neeman
