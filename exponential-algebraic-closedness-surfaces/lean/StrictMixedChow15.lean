module
public import StrictProperExclusions15
@[expose] public section
noncomputable section
open Set Algebra Cardinal
open scoped Classical
namespace EAC.ResultI.Return14
variable {a n:ℕ}
/-- On a single base open, an exceptional irreducible component either never meets a
fiber or has its own nonzero projective record of strictly smaller relative dimension. -/
def exclusionValid {B:Set (Vec a)} (main:ChowData B n) (Z:Set (Vec (a+n))) (τ:CoordRing B→ₐ[ℂ]ℂ) :
  Option (ChowData B n)→Prop
  | none => baseFibre Z (baseSlot B τ)=∅
  | some e => e.d<main.d ∧ e.valid Z τ

theorem mixed_chow_records {ι:Type} [Fintype ι] (Y:Set (Vec (a+n))) (pr:ClosedPrime Y)
    (Z:ι→Set (Vec (a+n))) (zp:∀i,ClosedPrime (Z i)) (strict:∀i,Z i⊂Y) :
    let B:=affineBase (a:=a) (n:=n) Y
    ∃c:ChowData B n,∃E:ι→Option (ChowData B n),∃h:CoordRing B,h≠0 ∧
    trdeg ℂ (CoordRing Y)=trdeg ℂ (CoordRing B)+c.d ∧
    ∀τ:CoordRing B→ₐ[ℂ]ℂ,τ h≠0 →c.valid Y τ ∧ ∀i,exclusionValid c (Z i) τ (E i) := by
  let B:=affineBase (a:=a) (n:=n) Y
  letI : (coordIdeal B).IsPrime:=coordPrime B (base_hull_prime Y pr)
  obtain ⟨c,dim,t,nt,main⟩:=chow_data (a:=a) (n:=n) Y pr
  have each (i:ι):∃E:Option (ChowData B n),∃g:CoordRing B,g≠0 ∧∀τ:CoordRing B→ₐ[ℂ]ℂ,τ g≠0 →
      exclusionValid c (Z i) τ E := by
    by_cases e:affineBase (a:=a) (n:=n) (Z i)=B
    · have input:=chow_data (a:=a) (n:=n) (Z i) (zp i)
      dsimp only at input
      rw [e] at input
      obtain ⟨D,rk,g,ng,hit⟩:=input
      have lt:=proper_subvariety_degree (zp i) pr (strict i)
      rw [rk,dim] at lt
      have small:D.d<c.d := by
        by_contra! ge
        exact (not_le_of_gt lt) (add_le_add_right (by exact_mod_cast ge : (c.d:Cardinal)≤D.d) _)
      exact ⟨some D,g,ng,fun τ live=>⟨small,hit τ live⟩⟩
    · obtain ⟨g,ng,gone⟩:=absent_on_open (zp i) (strict i).le e
      exact ⟨none,g,ng,gone⟩
  choose E g ng ok using each
  refine ⟨c,E,t*∏i,g i,mul_ne_zero nt (Finset.prod_ne_zero_iff.mpr (fun i _=>ng i)),dim,fun τ live=>?_⟩
  rw [map_mul,map_prod] at live
  exact ⟨main τ (left_ne_zero_of_mul live),fun i=>ok i τ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul live) i (Finset.mem_univ _))⟩
end EAC.ResultI.Return14
end
