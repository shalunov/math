import RR.ModelDotCube
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

namespace Energy
variable {F H : Real M → N M} {c : Coins m} {Y : Γ → Real M} {r : Rays M}

variable {P Q : N M → Prop}
def term (c : Coins m) (F : Real M → N M) (P : N M → Prop) (i : N M) :=
  cond c F (if P i then S i else i)
def part (c : Coins m) (F : Real M → N M) (P : N M → Prop) (k : N M) :=
  partialSum (term c F P) k
def flat (c : Coins m) (F : Real M → N M) (k : N M) :=
  partialSum (cond c F) k

theorem termD (c : Coins m) (u : Measured F) (p : LocalPred M P) : Scalar (term c F P) :=
  fun i x => condD c u (Num.cond (p i) i.s i) x
theorem partD (c : Coins m) (u : Measured F) (p : LocalPred M P) :
    Scalar (part c F P) := sumD (termD c u p)
theorem flatD (c : Coins m) (u : Measured F) : Scalar (flat c F) :=
  sumD (X:=cond c F) (fun i x => condD c u i x)
theorem pullD (r : Rays M) (s : N M) {X : N M → Real M → N M}
    (h : Scalar X) : Scalar (fun i x => X i (r.act s x)) :=
  fun i x => h i (r.actD (Num.const _) x)

theorem cancellation (c : Coins m) (r : Rays M) (s : N M)
    (u : Measured F) (v : Measured H) (p : LocalPred M P) (q : LocalPred M Q)
    (h : ∀ i, i < k → P i → ∀ j, j < n → Q j →
      Orth c (fun x => cond c F (S i) (r.act s x)) (fun x => cond c F i (r.act s x))
        (cond c H (S j)) (cond c H j)) :
    Orth c (fun x => part c F P k (r.act s x)) (fun x => flat c F k (r.act s x))
      (part c H Q n) (flat c H n) := by
  have a : Scalar (fun i x => term c F P i (r.act s x)) := pullD r s (termD c u p)
  have b : Scalar (fun i x => cond c F i (r.act s x)) :=
    pullD r s (X:=cond c F) (fun i x => condD c u i x)
  apply orth_sum c (X:=fun i x => term c F P i (r.act s x))
    (Z:=fun i x => cond c F i (r.act s x)) (n:=k) a b
    (Scalar.row (partD c v q) _) (Scalar.row (flatD c v) _)
  intro i l
  apply Orth.sym
  apply orth_sum c (n:=n) (termD c v q) (X:=term c H Q) (Z:=cond c H)
    (fun j x => condD c v j x) (Scalar.row a i) (Scalar.row b i)
  intro j t
  apply Orth.sym
  by_cases e : P i
  · by_cases f : Q j
    · simpa only [term,ite_eq_left e,ite_eq_left f] using h i l e j t f
    simp only [term,ite_eq_right f,Orth]
  simp only [term,ite_eq_right e,Orth]
  exact comm _ _

def rising (r : Rays M) (s i : N M) := s ≠ r.tag i
theorem riseD (r : Rays M) (s : N M) : LocalPred M (rising r s) :=
  fun i => ((Num.const s).eq ((FnV.fixed r.tagIn).call i)).neg

theorem rising_orthogonal (c : Coins m) (u : Measured F) (v : Window c.width F)
    (p : Measured H) (q : Window c.width H) (t : r.Reaches s k c.width) (b : n ≤ c.width) :
    Orth c (fun x => part c F (rising r s) k (r.act s x)) (fun x => flat c F k (r.act s x))
      (part c H (rising r s) n) (flat c H n) :=
  cancellation c r s u p (riseD _ _) (riseD _ _)
    (fun _ l e _ a d => orthogonal c u v p q t l (tll a b) e d)

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
