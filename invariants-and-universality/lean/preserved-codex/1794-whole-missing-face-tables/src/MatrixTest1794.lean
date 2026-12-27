import GraphCount1794

/-! Evaluate condition graphs in the hereditary extension by the same filter. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}

def MatrixRow (O H g w y : Obj.{u}) :=
  ∀ x ∈ O, x ∈ y ↔ ∃ p ∈ g, tag3 w x p ∈ H

namespace Bound
variable (l : Bound V C R g e k T S)
include l

theorem tripleTest (h i j p : ℕ) :
    Test V C g T k (fun v => tag3 (v i) (v j) (v p) ∈ v h) := by
  let n := i+j+p+1
  have hi : i ≠ n := by unfold n; omega
  have hj : j ≠ n := by unfold n; omega
  have hp : p ≠ n := by unfold n; omega
  have hi' : i ≠ n+1 := by omega
  have hj' : j ≠ n+1 := by omega
  have hp' : p ≠ n+1 := by omega
  have hi'' : i ≠ n+2 := by omega
  have hj'' : j ≠ n+2 := by omega
  have hp'' : p ≠ n+2 := by omega
  apply (l.someTest h n (l.someTest n (n+1) (l.someTest (n+1) (n+2)
    (l.andTest (l.pairTest n (n+2) p) (l.pairTest (n+2) i j))))).congr
  intro v
  simp only [put,ite_eq_left,ite_eq_right hi,ite_eq_right hj,ite_eq_right hp,
    ite_eq_right hi',ite_eq_right hj',ite_eq_right hp',ite_eq_right hi'',
    ite_eq_right hj'',ite_eq_right hp'',ite_eq_right (show n ≠ n+1 by omega),
    ite_eq_right (show n ≠ n+2 by omega)]
  constructor
  · rintro ⟨_,hx,_,_,_,_,r,t⟩
    exact (PSet.Mem.congr_left (r.trans (pairSet_congr t (.refl _)))).mp hx
  · intro h
    obtain ⟨_,hu,hy,_⟩ := both (pairSet (v i) (v j)) (v p)
    exact ⟨_,h,_,hu,_,hy,.refl _,.refl _⟩

theorem iffTest {f h : Env.{u} → Prop} (a : Test V C g T k f)
    (b : Test V C g T k h) : Test V C g T k (fun v => f v ↔ h v) :=
  (l.andTest (l.impTest a b) (l.impTest b a)).congr fun _ => iff_iff_implies_and_implies.symm

theorem readsTest : Test V C g T k (fun v => ∃ u ∈ v 0, ∃ x ∈ u, ∃ y ∈ u,
    (v 0).Equiv (pairSet x y) ∧ MatrixRow (v 1) (v 2) (v 3) x y) :=
  l.someTest 0 4 (l.someTest 4 5 (l.someTest 4 6 (l.andTest (l.pairTest 0 5 6)
    (l.allTest 1 7 (l.iffTest (l.memTest 7 6) (l.someTest 3 8 (l.tripleTest 2 5 7 8)))))))

end Bound

end IU1794.Extension.Internal.Ordinary.Total
end
