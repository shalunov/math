module
public import StrictMovingRecords15
@[expose] public section
noncomputable section
open Set Algebra Cardinal Filter Topology
open scoped Classical
namespace EAC.ResultI.Return14
variable {a n:ℕ}
def exclusionReturns {B:Set (Vec a)} (c:ChowData B n) (Z:Set (Vec (a+n)))
    (τ:ℕ→CoordRing B→ₐ[ℂ]ℂ) (D:ℕ→Vec (n+1)) (b:ℕ→ℕ) : Option (ChowData B n)→Prop
  | none=>∀j,baseFibre Z (baseSlot B (τ j))=∅
  | some e=>e.d<c.d ∧ e.returns Z τ D b

theorem mixed_path_returns {ι:Type} [Fintype ι] {B:Set (Vec a)} (Y:Set (Vec (a+n)))
    (Z:ι→Set (Vec (a+n))) (c:ChowData B n) (E:ι→Option (ChowData B n))
    (τ:ℕ→CoordRing B→ₐ[ℂ]ℂ) (D:ℕ→Vec (n+1)) (nd:∀j i,D j i≠0)
    (all:∀j,c.valid Y (τ j) ∧∀i,exclusionValid c (Z i) (τ j) (E i)) :
    ∃b:ℕ→ℕ,StrictMono b ∧c.returns Y τ D b ∧∀i,exclusionReturns c (Z i) τ D b (E i) := by
  let C:Option ι→ChowData B n:=fun k=>k.elim c (fun i=>(E i).getD c)
  let W:Option ι→Set (Vec (a+n)):=fun k=>k.elim Y (fun i=>if (E i).isSome then Z i else Y)
  have h (k:Option ι) (j:ℕ):(C k).valid (W k) (τ j):=by
    rcases k with _|i
    · exact (all j).1
    · have hi:=(all j).2 i
      cases e:E i with
      | none=>simpa [C,W,e] using (all j).1
      | some b=>rw [e] at hi;simpa [C,W,e] using hi.2
  obtain ⟨b,mb,rs⟩:=records_return C W τ D nd h
  refine ⟨b,mb,rs none,fun i=>?_⟩
  cases e:E i with
  | none=> intro j;simpa [e,exclusionValid] using (all j).2 i
  | some t=>
    have small:=(all 0).2 i;rw [e] at small
    exact ⟨small.1,by simpa [C,W,e] using rs (some i)⟩

/-- Actual mixed, two-sided affine support return, simultaneous over one principal base open.
Along any sequence of the true parameters and any moving diagonal torus translate, the
main support and all surviving lower-dimensional exceptions have simultaneous honest
projective polynomial limits, and their finite points are precisely the sequential limits. -/
theorem mixed_return_on_open {ι:Type} [Fintype ι] (Y:Set (Vec (a+n))) (pr:ClosedPrime Y)
    (Z:ι→Set (Vec (a+n))) (zp:∀i,ClosedPrime (Z i)) (strict:∀i,Z i⊂Y) :
    let B:=affineBase (a:=a) (n:=n) Y
    ∃c:ChowData B n,∃E:ι→Option (ChowData B n),∃h:CoordRing B,h≠0 ∧
    trdeg ℂ (CoordRing Y)=trdeg ℂ (CoordRing B)+c.d ∧
      ∀τ:ℕ→CoordRing B→ₐ[ℂ]ℂ,(∀j,τ j h≠0)→∀D:ℕ→Vec (n+1),(∀j i,D j i≠0)→
      ∃b:ℕ→ℕ,StrictMono b ∧c.returns Y τ D b ∧∀i,exclusionReturns c (Z i) τ D b (E i) := by
  obtain ⟨c,E,h,nh,rank,val⟩:=mixed_chow_records Y pr Z zp strict
  exact ⟨c,E,h,nh,rank,fun τ live D nd=>mixed_path_returns Y Z c E τ D nd (fun j=>val _ (live j))⟩
end EAC.ResultI.Return14
end
