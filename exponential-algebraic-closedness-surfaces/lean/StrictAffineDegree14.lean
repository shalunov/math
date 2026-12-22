module
public import StrictGenericIncidence14
public import StrictPrimeEquation14
@[expose] public section
noncomputable section
open Set MvPolynomial Algebra Cardinal
open scoped Classical
namespace EAC.ResultI.Return14
variable {n d : ℕ}

abbrev coordIdeal (Y : Set (Vec n)) := StrictCone.annIdeal Y
abbrev CoordRing (Y : Set (Vec n)) := MvPolynomial (Fin n) ℂ ⧸ coordIdeal Y
def variableAt (Y : Set (Vec n)) (i : Fin n) : CoordRing Y := Ideal.Quotient.mk _ (X i)
def atPoint (Y : Set (Vec n)) (y : Vec n) (hy : y∈Y) : CoordRing Y →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ (coordIdeal Y) (aeval y) (fun p h=>by simpa only [aeval_eq_eval] using h y hy)

theorem atPoint_var (Y : Set (Vec n)) (y : Vec n) (hy : y∈Y) (i : Fin n) :
    atPoint Y y hy (variableAt Y i)=y i := aeval_X y i

theorem points_separate (Y : Set (Vec n)) (v : CoordRing Y) (h : ∀y,∀hy:y∈Y,atPoint Y y hy v=0) : v=0 := by
  obtain ⟨P,rfl⟩:=Ideal.Quotient.mk_surjective v
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (fun y hy=>by simpa [atPoint,aeval_eq_eval] using h y hy)

theorem coordPrime (Y : Set (Vec n)) (prime : ClosedPrime Y) : (coordIdeal Y).IsPrime :=
  StrictCone.annPrime prime

theorem variableAt_spans (Y : Set (Vec n)) : Algebra.adjoin ℂ (range (variableAt Y))=⊤ := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  have eq : aeval (R:=ℂ) (variableAt Y) = Ideal.Quotient.mkₐ ℂ (coordIdeal Y) := by
    ext i; simp [variableAt]
  rw [eq,AlgHom.range_eq_top]
  exact Ideal.Quotient.mkₐ_surjective ℂ _

theorem coordinate_degree (Y : Set (Vec n)) (prime : ClosedPrime Y) (upper : ¬AtLeast Y id (d+1)) :
    Algebra.trdeg ℂ (CoordRing Y)≤d := by
  letI : (coordIdeal Y).IsPrime := coordPrime Y prime
  let b := variableAt Y
  let A := Algebra.adjoin ℂ (range b)
  have surj : Function.Surjective (algebraMap A (CoordRing Y)) := fun x=>
    ⟨⟨x,show x∈Algebra.adjoin ℂ (range (variableAt Y)) from variableAt_spans Y ▸ trivial⟩,rfl⟩
  letI : Algebra.IsAlgebraic A (CoordRing Y) := ⟨fun x=>by obtain ⟨a,rfl⟩:=surj x; exact isAlgebraic_algebraMap a⟩
  obtain ⟨B,sub,bas⟩:=exists_isTranscendenceBasis_subset (R:=ℂ) (range b)
  by_contra! gt
  have high : (d+1:ℕ) ≤ #B := by
    rw [bas.cardinalMk_eq_trdeg,Nat.cast_add,Nat.cast_one]
    exact natCast_add_one_le_iff.mpr gt
  rw [←mk_fin] at high
  obtain ⟨u⟩:=(Cardinal.le_def _ _).mp high
  choose s hs using fun i : Fin (d+1)=>(show ∃j,b j=(u i).val from sub (u i).property)
  have is : Function.Injective s := fun i j e=>u.injective (Subtype.ext ((hs i).symm.trans (e ▸ hs j)))
  apply upper
  refine ⟨⟨s,is⟩,?_⟩
  intro f hf hz v
  obtain ⟨P,hP⟩:=as_polynomial hf
  have ind : AlgebraicIndependent ℂ (fun i=>b (s i)) := by
    simp_rw [hs]; exact bas.1.comp u u.injective
  have eq : aeval (fun i=>b (s i)) P=0 := by
    apply points_separate
    intro y hy
    rw [MvPolynomial.comp_aeval_apply]
    change aeval (R:=ℂ) (fun i=>atPoint Y y hy (variableAt Y (s i))) P=0
    simp only [atPoint_var,aeval_eq_eval,←hP]
    exact hz y hy
  have zero := (algebraicIndependent_iff.mp ind) P eq
  rw [hP,zero,map_zero]
end EAC.ResultI.Return14
end
