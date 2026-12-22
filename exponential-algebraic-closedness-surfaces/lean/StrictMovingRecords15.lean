module
public import StrictCompactRecords15
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Return14
variable {a n N q m:ℕ}
def ChowData.coeffs {B:Set (Vec a)} (c:ChowData B n) (τ:CoordRing B→ₐ[ℂ]ℂ) : Vec c.m :=
  fun i=>τ (c.A i)/τ (c.Q i)

theorem scaled_live (v:HExp q N m) (c:Vec m) (D:Vec N) (nd:∀i,D i≠0) (live:∃H,HEval v c H≠0) :
    ∃H,HEval v (scaledRecord v c D) H≠0 := by
  obtain ⟨H,h⟩:=live
  let G:HBlocks q N:=fun l i=>H l i / D i
  have eq:scaledRows D G=H:=by ext l i; exact div_mul_cancel₀ _ (nd i)
  exact ⟨G,by rwa [scaled_heval,eq]⟩

/-- An actual subsequential projective record of the translated geometric fibres. -/
def ChowData.returns {B:Set (Vec a)} (c:ChowData B n) (Y:Set (Vec (a+n)))
    (τ:ℕ→CoordRing B→ₐ[ℂ]ℂ) (D:ℕ→Vec (n+1)) (b:ℕ→ℕ) : Prop :=
    ∃s:Vec c.m, (∃H,HEval c.w s H≠0) ∧
      (∀p,¬AtLeast (normalizedChart (HSupport c.w s) p) id (c.d+1)) ∧
      (∃g:ℕ→Vec c.m,Tendsto g atTop (𝓝 s) ∧ ∀j,∃k:ℂ,k≠0∧
        ∀H,HEval c.w (g j) H=k*HEval c.w (scaledRecord c.w (c.coeffs (τ (b j))) (D (b j))) H) ∧
      AffineReturn (fun j=>diagAffine (D (b j)) '' baseFibre Y (baseSlot B (τ (b j)))) {z|Fin.cons 1 z∈HSupport c.w s}

/-- No convergence of raw Chow vectors or prior cycle-limit assertion is needed: the same
subsequence works for all records, for arbitrary actual parameters and torus translations. -/
theorem records_return {ι:Type} [Fintype ι] {B:Set (Vec a)} (c:ι→ChowData B n) (Y:ι→Set (Vec (a+n)))
    (τ:ℕ→CoordRing B→ₐ[ℂ]ℂ) (D:ℕ→Vec (n+1)) (nd:∀j i,D j i≠0)
    (val:∀i j,(c i).valid (Y i) (τ j)) :
    ∃b:ℕ→ℕ,StrictMono b ∧∀i,(c i).returns (Y i) τ D b := by
  let raw i j:=scaledRecord (c i).w ((c i).coeffs (τ j)) (D j)
  have live (i j):∃H,HEval (c i).w (raw i j) H≠0:=by
    obtain ⟨_,_,_,_,nz,_⟩:=val i j
    exact scaled_live _ _ _ (nd j) nz
  obtain ⟨b,mono,res⟩:=simultaneous_records _ _ (fun i=>(c i).w) raw live
  refine ⟨b,mono,fun i=>?_⟩
  obtain ⟨s,nz,g,lim,actual⟩:=res i
  refine ⟨s,nz,chow_dimension _ _ nz,⟨g,lim,actual⟩,?_⟩
  apply actual_affine_return (c i).w _ (fun j=>(c i).coeffs (τ (b j))) _ (fun j=>nd (b j)) _ g _ s lim nz
  · intro j;obtain ⟨_,_,_,_,_,hit⟩:=val i (b j);exact hit
  · intro j H; obtain ⟨k,nk,eq⟩:=actual j
    rw [eq H,mul_eq_zero,or_iff_right nk]
end EAC.ResultI.Return14
end
