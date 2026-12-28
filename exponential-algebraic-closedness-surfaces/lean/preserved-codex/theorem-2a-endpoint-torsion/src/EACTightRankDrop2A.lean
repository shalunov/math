module
public import EACTightRestore2A
public import RelativeOriginalSupport14

/-!
# Theorem 2A. Subtracting the tight rank

The estimates are equivalences of the original "at least" predicates, so
they give both directions of each dimension identity. In the additive
identity the joint set contains *all* original arguments. For the paired
identity there is no restriction on the integral matrix U.
-/
@[expose] public section
noncomputable section
open Set Cardinal EAC.ResultI EAC.ResultI.Count.HP.Path
open EAC.ResultI.Count.HP.Path.Relative
namespace EAC.Theorem2A

variable {n k m r d : ℕ} {K : Type} [Field K] [Algebra ℂ K]
    {V : Set (Point n)} {A : Rows k n} {B : Rows n k} {H : Rows m n} {D : Rows n m}
    {q : (Point n → ℂ) →ₐ[ℂ] K}

/-- The surjectivity formulation of the combined-row calculation of
RelativeOriginalSupport14. -/
theorem combined_surjective (dims : k+m=n) (he : B*A+D*H=1)
    {U : Rows r m} (hU : Indep U) : Indep (combined A (U*H)) := by
  obtain ⟨hAB,hAD,hHB,hHD⟩ := complement_blocks A B H D dims he
  have add {a b : ℕ} (M : Rows a b) (x y : Vec b) : addMap M (x+y) = addMap M x + addMap M y := by
    funext i; simp [addMap,lin,mul_add,Finset.sum_add_distrib]
  have zero {a b : ℕ} (x : Vec b) : addMap (0 : Rows a b) x = 0 := by funext i; simp [addMap,lin]
  intro y
  let v : Vec k := fun i => y (finSumFinEquiv (.inl i))
  let w : Vec r := fun i => y (finSumFinEquiv (.inr i))
  obtain ⟨z,hz⟩ := hU w
  let x := addMap B v + addMap D z
  have hA : addMap A x = v := by
    rw [show x = _ from rfl,add,← add_comp,← add_comp,hAB,hAD,EAC.add_one,zero,add_zero]
  have hH : addMap H x = z := by
    rw [show x = _ from rfl,add,← add_comp,← add_comp,hHB,hHD,EAC.add_one,zero,zero_add]
  refine ⟨x,funext (fun i => ?_)⟩
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  cases i with
  | inl i =>
    change lin (combined A (U*H) _) x = _
    rw [combined_left]; exact congrFun hA i
  | inr i =>
    change lin (combined A (U*H) _) x = _
    rw [combined_right]
    exact congrFun ((add_comp U H x).trans ((congrArg (addMap U) hH).trans hz)) i

theorem combined_range (q : (Point n → ℂ) →ₐ[ℂ] K) (A : Rows k n) (H : Rows m n) :
    ran q (block (combined A H)) = ran q (block A) ∪ ran q (block H) := by
  have h₁ : axSet q (combined A H) = axSet q A ∪ axSet q H := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨(i|i),rfl⟩ := finSumFinEquiv.surjective i
      · exact Or.inl ⟨i,by simp only [addMap,combined_left]⟩
      · exact Or.inr ⟨i,by simp only [addMap,combined_right]⟩
    rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨finSumFinEquiv (.inl i),by simp only [addMap,combined_left]⟩
    · exact ⟨finSumFinEquiv (.inr i),by simp only [addMap,combined_right]⟩
  have h₂ : mySet q (combined A H) = mySet q A ∪ mySet q H := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨(i|i),rfl⟩ := finSumFinEquiv.surjective i
      · exact Or.inl ⟨i,by simp only [monMap,combined_left]⟩
      · exact Or.inr ⟨i,by simp only [monMap,combined_right]⟩
    rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨finSumFinEquiv (.inl i),by simp only [monMap,combined_left]⟩
    · exact ⟨finSumFinEquiv (.inr i),by simp only [monMap,combined_right]⟩
  unfold block
  rw [ran_pair,ran_pair,ran_pair,h₁,h₂,union_union_union_comm]

theorem tight_rank (hv : Hyp V) (ht : Tight V A) (hq : Generic V q) :
    trank ℂ (ran q (block A)) = k := by
  exact le_antisymm (rank_bound hq ht.2.2.2.2)
    (rank_low hv.1 hq (fun i => clear_pair A (Poly.x i))
      (hv.2.2.2 k ht.1 ht.2.1.le A ht.2.2.1))

theorem projection_rank_le (hv : Hyp V) (hf : Fold V) (A : Rows k n) (hq : Generic V q) :
    trank ℂ (ran q (block A)) ≤ n := by
  let M := geom K
  have hs : ran q (block A) ⊆ M.closure (ran q coords) := by
    unfold block
    rw [ran_pair]
    refine union_subset ((additive_span q A).trans (M.closure_mono ?_)) ?_
    · rintro _ ⟨i,rfl⟩
      exact ⟨.inl i,rfl⟩
    exact (show mySet q A ⊆ ran q (joint A) by rw [ran_joint]; exact subset_union_right).trans
      (joint_span q hv hq A)
  exact (M.cRk_mono hs).trans ((M.cRk_closure _).le.trans (rank_bound hq hf.2))

theorem joint_complement_rank (q : (Point n → ℂ) →ₐ[ℂ] K) (he : B*A+D*H=1) :
    trank ℂ (ran q (joint A)) = trank ℂ (ran q (block A) ∪ axSet q H) := by
  let M := geom K
  unfold block
  rw [ran_pair,ran_joint]
  have hl (S T : Set K) (h : S ⊆ M.closure T) : M.cRk S ≤ M.cRk T :=
    (M.cRk_mono h).trans (M.cRk_closure _).le
  have hX : ran q Prod.fst ⊆ ran q Prod.fst ∪ mySet q A := subset_union_left
  apply le_antisymm
  · apply hl
    exact union_subset ((additive_complement_span q A B H D he).trans (M.closure_mono
      (union_subset_union subset_union_left Subset.rfl)))
      ((subset_union_right.trans subset_union_left).trans (M.subset_closure _ (by simp [M,geom])))
  apply hl
  exact union_subset (union_subset ((additive_span q A).trans (M.closure_mono hX))
    (subset_union_right.trans (M.subset_closure _ (by simp [M,geom]))))
    ((additive_span q H).trans (M.closure_mono hX))

theorem relative_rank_test (hv : Hyp V) (ht : Tight V A) (hq : Generic V q)
    {T : Set K} (hT : T.Finite) (d : ℕ) :
    (d : Cardinal) ≤ trank (baseClosure (atPair q A)) T ↔
      ((k+d : ℕ) : Cardinal) ≤ trank ℂ (ran q (block A) ∪ T) := by
  rw [trank_union_closure,tight_rank hv ht hq]
  obtain ⟨l,hl⟩ := lt_aleph0.mp (trank_finite (baseClosure (atPair q A)) hT)
  change (d : Cardinal) ≤ trank (baseClosure (atPair q A)) T ↔
    ((k+d : ℕ) : Cardinal) ≤ (k : Cardinal) + trank (baseClosure (atPair q A)) T
  rw [hl,← Nat.cast_add]
  exact_mod_cast (show d ≤ l ↔ k+d ≤ k+l by omega)

theorem drop_project (hv : Hyp V) (ht : Tight V A) (hq : Generic V q)
    (G : Rows r n) (d : ℕ) :
    (d : Cardinal) ≤ trank (baseClosure (atPair q A)) (ran q (block G)) ↔
      ProjectDim V (combined A G) (k+d) := by
  rw [relative_rank_test hv ht hq (T := ran q (block G)) (finite_range _) d,← combined_range]
  exact ⟨rank_high hq,rank_low hv.1 hq (fun i => clear_pair _ (Poly.x i))⟩

theorem drop_additive (hv : Hyp V) (ht : Tight V A) (hq : Generic V q)
    (he : B*A+D*H=1) (d : ℕ) :
    (d : Cardinal) ≤ trank (baseClosure (atPair q A)) (axSet q H) ↔
      AtLeast V (joint A) (k+d) := by
  rw [relative_rank_test hv ht hq (T := axSet q H) (finite_range _) d,← joint_complement_rank q he]
  refine ⟨rank_high hq,fun h => ?_⟩
  rw [ran_joint]
  exact joint_low hv.1 hq h

theorem drop_total (hv : Hyp V) (hf : Fold V) (ht : Tight V A) (hq : Generic V q)
    (dims : k+m=n) (he : B*A+D*H=1) (d : ℕ) :
    (d : Cardinal) ≤ trank (baseClosure (atPair q A)) (ran q (block H)) ↔ d ≤ m := by
  rw [drop_project hv ht hq]
  constructor
  · intro h
    have hl := rank_low hv.1 hq (F := block (combined A H))
      (fun i => clear_pair _ (Poly.x i)) h
    have hh := hl.trans (projection_rank_le hv hf _ hq)
    have : k+d ≤ n := by exact_mod_cast hh
    omega
  intro hd
  have hi := combined_surjective dims he (U := (1 : Rows m m))
    (fun x => ⟨x,EAC.add_one x⟩)
  rw [Matrix.one_mul] at hi
  exact (hv.2.2.2 (k+m) (by have := ht.1; omega) dims.le _ hi).down (by omega)

end EAC.Theorem2A
end
