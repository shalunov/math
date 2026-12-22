module
public import WeightedCylinderBanks15
public import WeightedCylinderJet15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {n:ℕ}

abbrev emptyRows : Fin 0→Normal14.BP n:=Fin.elim0

theorem sums_off_time {A:Type*} [AddCommMonoid A] (F:Fin (n+1)→Fin (n+1)→Fin (n+1)→Fin (n+1)→A)
    (hz:∀l j k i,l=0 ∨ j=0 ∨ k=0 ∨ i=0→F l j k i=0):
    (∑l,∑j,∑k,∑i,F l j k i)=∑l:Fin n,∑j:Fin n,∑k:Fin n,∑i:Fin n,F l.succ j.succ k.succ i.succ:=by
  simp only [Fin.sum_univ_succ];simp [hz]

/-- Exact Fubini formula on an actual irreducible surface times a complex
time line. Applies to displaced Newton potentials which may vary in t. -/
theorem levi_time_slice (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id 3) (π:Vec n→Vec 2)
    (f H G:Vec (n+1)→ℂ) (fc:Continuous f) (fs:HasCompactSupport f) (hs:Smooth H) (gs:Smooth G):
    leviAction (cylinder S) (cylProjection π) (fun _:Fin 1=>X 0) (fun _:Fin 1=>X 0) f H G=
      ∫t:ℂ,leviAction S π emptyRows emptyRows (f∘timePair t) (H∘timePair t) (G∘timePair t):=by
  let h:=fun (l j k i:Fin (n+1)) (x:Vec (n+1))=>leviCoeff i j H x*f x*leviCoeff k l G x
  have cont (l j k i):Continuous (h l j k i):=(((leviCoeff_smooth i j hs).continuous.mul fc).mul ((leviCoeff_smooth k l gs).continuous))
  have compact (l j k i):HasCompactSupport (h l j k i):=fs.mul_left.mul_right
  let row:=fun (t:ℂ) (i k:Fin (n+1)) (m:Fin 2)=>slicePoly t (twoRows i k m)
  let elem:=fun (l j k i:Fin (n+1)) (t:ℂ)=>cycleCoeff S π (row t i k) (row t j l) ((h l j k i)∘timePair t)
  have int (l j k i):Integrable (elem l j k i) volume:=
    slice_integrable S π (twoRows i k) (twoRows j l) (h l j k i) pr up (cont ..) (compact ..)
  have split (l j k i):cycleCoeff (cylinder S) (cylProjection π) (doubleBank i k (fun _:Fin 1=>X 0)) (doubleBank j l (fun _:Fin 1=>X 0)) (h l j k i)=∫t:ℂ,elem l j k i t:=by
    rw [timeBank_rotate];exact cycleCoeff_time _ _ _ _ _ (coeffForm_integrable _ (cylinder_prime pr) (cylinder_dim_upper up) _ _ _ _ (cont ..) (compact ..))
  change (∑l,∑j,∑k,∑i,cycleCoeff _ _ _ _ (h l j k i))=_
  simp_rw [split]
  calc _= ∫t:ℂ,∑l,∑j,∑k,∑i,elem l j k i t:=by
         have i₁ l j k:=integrable_finsetSum Finset.univ (fun i _=>int l j k i)
         have i₂ l j:=integrable_finsetSum Finset.univ (fun k _=>i₁ l j k)
         have i₃ l:=integrable_finsetSum Finset.univ (fun j _=>i₂ l j)
         rw [integral_finsetSum _ (fun l _=>i₃ l)]
         apply Finset.sum_congr rfl;intro l _;rw [integral_finsetSum _ (fun j _=>i₂ l j)]
         apply Finset.sum_congr rfl;intro j _;rw [integral_finsetSum _ (fun k _=>i₁ l j k)]
         apply Finset.sum_congr rfl;intro k _;rw [integral_finsetSum _ (fun i _=>int l j k i)]
       _=_:=by
         apply integral_congr_ae;apply ae_of_all;intro t
         have zero (l j k i:Fin (n+1)) (z:l=0 ∨ j=0 ∨ k=0 ∨ i=0):elem l j k i t=0:=by
           apply cycleCoeff_constRow
           rcases z with rfl|rfl|rfl|rfl
           · exact Or.inr ⟨1,t,slice_X_zero _⟩
           · exact Or.inr ⟨0,t,slice_X_zero _⟩
           · exact Or.inl ⟨1,t,slice_X_zero _⟩
           · exact Or.inl ⟨0,t,slice_X_zero _⟩
         change (∑l,∑j,∑k,∑i,elem l j k i t)=leviAction S π emptyRows emptyRows _ _ _
         rw [sums_off_time _ zero,leviAction]
         refine Finset.sum_congr rfl fun l _=>Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun k _=>Finset.sum_congr rfl fun i _=>?_
         have rc (i k:Fin n):row t i.succ k.succ=doubleBank i k emptyRows:=by
           funext m;fin_cases m <;>exact slice_X_succ _ _
         simp only [elem,rc,h];apply congrArg _;funext z
         rw [slice_coeff H hs i j t,slice_coeff G gs k l t];rfl
end EAC.ResultI.Weighted15
end
