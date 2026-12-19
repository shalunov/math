module
public import GridPairs
@[expose] public section
noncomputable section
open Set Submodule
namespace EAC.ResultI.Count
variable {n : ℕ} {K : Type} [Field K] [Algebra ℂ K] {V E : Set (Point n)}
  {q : (Point n → ℂ) →ₐ[ℂ] K} {F : fiberRing q}
  {P : Pattern (ExpIndex n)} {r : ExpIndex n} {m : ℕ}

theorem pair_norm (hP : Groups F.support P) {x : Vec n} {B : ℝ}
    (hx : supportBox (q := q) F r m B x) {i j} (hij : pair P i j) :
    ‖lin (row i j) x‖ ≤ 2*B := by
  obtain ⟨u,hu,hi,hj⟩ := hij
  have hsub := (hP.1 u hu).2
  have hh : lin (row i j) x =
      lin (asRow i - asRow r) x - lin (asRow j - asRow r) x := by
    simp [row,lin,sub_mul,Finset.sum_sub_distrib]
  rw [hh,two_mul]
  exact (norm_sub_le ..).trans (add_le_add (hx.1 i (hsub hi)) (hx.1 j (hsub hj)))

namespace Display
variable (D : Display (q := q) F)

def window (E : Set (Point n)) (P : Pattern (ExpIndex n)) (r : ExpIndex n) (m : ℕ)
    (t : ℝ) (x : Vec n) :=
  2 ≤ t^12 ∧ supportBox (q := q) F r m (t^12) x ∧ graph x ∈ E ∧ D.fits P x

theorem values (hP : Groups F.support P) (h : D.Few E P m) :
    ImageSmall 1 (D.window E P r m) (tag P) := by
  apply (Small.map h (pad F.support)).mono
  rintro t _ ⟨x,⟨ht,hb,he,hf⟩,rfl⟩
  exact ⟨_,⟨ht,D.integral he hf hb.2⟩,pad_graph _ _ hP x⟩

theorem narrow (hq : Generic V q) (hc : AddDim V 1) (hp : Prime F)
    (hchar : noCharacter (q := q) F) (hP : Groups F.support P) (hn : ¬ Wide P) :
    Uniform 8 (D.window E P r m) (tag P) := by
  classical
  let a : ↥F.support → Aff q := fun i => D.a i.val
  obtain ⟨C,hC⟩ := affine_zeros hq hc a
  refine ⟨C+1,by simp,fun t ht b s hs => const_bound (C := C) ?_ ht _⟩
  rcases s.eq_empty_or_nonempty with h|⟨x,hx⟩
  · simp [h]
  have hf : ¬ ∀ u ∈ P, D.frozen x u = 0 := fun h =>
    hn (D.wide_of_frozen hq hc hp hchar hP (hs x hx).1.2.2.2 h)
  push Not at hf
  obtain ⟨u,hu,hne⟩ := hf
  apply hC (D.frozen x u) _ hne s
  · intro y hy
    exact D.fixed_zero ((hs x hx).2.trans (hs y hy).2.symm) (hs y hy).1.2.2.2 hu (hP.1 u hu).1
  · exact Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ _ (subset_span (show D.a i ∈ range a from
        ⟨⟨i,(hP.1 u hu).2 hi⟩,rfl⟩))

theorem broad (hq : Generic V q) (hc : AddDim V 1) (hf : Free V) (sub : E ⊆ V)
    (hP : Groups F.support P) (hw : Wide P)
    (grid : ∀ i j k l, pair P i j → pair P k l → Minor (row i j) (row k l) →
      Lattice V (row i j) (row k l)) :
    Uniform 8 (D.window E P r m) (tag P) := by
  obtain ⟨i,j,k,l,hi,hk,h⟩ := hw
  obtain ⟨C,hC,hh⟩ := (grid i j k l hi hk h).pull hq hc hf h
  refine ⟨C,hC,fun t ht b s hs => hh t ht (b i j) (b k l) s ?_⟩
  intro x hx
  obtain ⟨⟨_,hb,he,_⟩,heq⟩ := hs x hx
  refine ⟨⟨graph x,sub he,rfl⟩,pair_norm hP hb hi,pair_norm hP hb hk,?_⟩
  rw [← heq]
  simp [tag,hi,hk]

theorem pattern_count (hq : Generic V q) (hc : AddDim V 1) (hf : Free V) (sub : E ⊆ V)
    (hp : Prime F) (hchar : noCharacter (q := q) F) (hP : Groups F.support P)
    (few : D.Few E P m)
    (grid : ∀ i j k l, pair P i j → pair P k l → Minor (row i j) (row k l) →
      Lattice V (row i j) (row k l)) :
    Small 9 (D.window E P r m) := by
  apply ImageSmall.join (d := 8) (D.values hP few) _ (fun _ _ h => h)
  by_cases hw : Wide P
  · exact D.broad hq hc hf sub hP hw grid
  exact D.narrow hq hc hp hchar hP hw

end Display
end EAC.ResultI.Count
end
