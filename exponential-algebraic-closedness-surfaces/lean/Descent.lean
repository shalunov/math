module
public import Rank
@[expose] public section
noncomputable section
open Set Cardinal
namespace EAC.ResultI
variable {K : Type} [Field K] [Algebra ℂ K] {n k r d : ℕ}
  {V : Set (Point n)} {q : (Point n → ℂ) →ₐ[ℂ] K} {A : Rows k n}

/-- The intersection contains the projected additive tuple. -/
theorem compare_joint {m : ℕ} (s : Surface V) (hq : Generic V q) {B : Rows r n}
    (h : AtLeast (imageClosure V A) Prod.fst d)
    (hB : AtLeast V (joint B) m) :
    (d : Cardinal) + m ≤
      2 + (geom K).cRk (axSet q A ∪ mySet q B) := by
  let M := geom K
  let X := ran q Prod.fst
  let Y := axSet q A ∪ mySet q B
  have hX : M.cRk (M.closure X) ≤ 2 := by
    rw [M.cRk_closure]
    exact rank_bound (d := 2) hq s.2.2.2
  have hd : (d : Cardinal) ≤ M.cRk (M.closure X ∩ Y) :=
    (projected_low s.1.1 hq h).trans (M.cRk_mono
      (subset_inter (additive_span q A) subset_union_left))
  have hk : (m : Cardinal) ≤ M.cRk (M.closure X ∪ Y) :=
    (joint_low s.1.1 hq hB).trans (M.cRk_mono
      (union_subset_union (M.subset_closure X (by simp [M,geom])) subset_union_right))
  exact (add_le_add hd hk).trans ((M.cRk_inter_add_cRk_union_le _ _).trans
    (add_le_add hX le_rfl))

theorem rank_step : RankStep := by
  intro n k V A s hl hm
  have ht := hm.1
  have h1 := positive_dimension ht.1 (tight_projection s.1 ht).1
  have hj : AtLeast V (joint A) (k+1) := by
    by_contra h
    exact hl k A ⟨ht,h⟩
  have hle : ∀ d r, AtLeast (imageClosure V A) Prod.fst d → AtLeast V (joint A) r →
      d + r ≤ 2 + k := by
    intro d r hd hr
    apply with_generic s.1.2.1
    intro K _ _ _ q hq
    have hu := rank_bound (d := k) hq ht.2.2.2.2
    rw [ran_pair] at hu
    have hh := (compare_joint s hq hd hr).trans (add_le_add le_rfl hu)
    exact_mod_cast hh
  refine ⟨⟨h1,fun h => ?_⟩,hj,fun h => ?_⟩
  · have := hle _ _ h hj
    omega
  · have := hle _ _ h1 h
    omega

def mixed (A : Rows k n) (B : Rows r k) (p : Point n) :=
  Sum.elim (addMap A p.1) (monMap (B*A) p.2)

theorem mixed_bound (hc : ClosedG V) (hq : Generic V q) {B : Rows r k}
    (hB : Full (imageClosure V A) B) :
    (geom K).cRk (axSet q A ∪ mySet q (B*A)) ≤ r := by
  have hr : ran q (mixed A B) = axSet q A ∪ mySet q (B*A) := by
    ext x
    constructor
    · rintro ⟨(i|i),rfl⟩
      · exact Or.inl ⟨i,rfl⟩
      · exact Or.inr ⟨i,rfl⟩
    · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
      · exact ⟨.inl i,rfl⟩
      · exact ⟨.inr i,rfl⟩
  rw [← hr]
  apply rank_bound hq
  rintro ⟨u,hu⟩
  apply hB.2
  refine ⟨u,fun f hf hz => hu f hf fun p hp => ?_⟩
  have he : mixed A B p = joint B (pairMap A p) := by
    unfold mixed
    rw [mon_comp B A (hc.1 p hp)]
    rfl
  simp only [he]
  exact hz _ (map_into hc A hp)

theorem full_transfer : FullTransfer := by
  intro n k r V A B s m h hB
  have ht := m.1.1
  have hb := hB.1
  have sat : Sat (B*A) := by
    obtain ⟨U,hU⟩ := ht.2.2.2.1
    obtain ⟨W,hW⟩ := hb.2.2.2.1
    exact ⟨U*W,by rw [← Matrix.mul_assoc, Matrix.mul_assoc B,hU,Matrix.mul_one,hW]⟩
  have ind : Indep (B*A) := by
    intro x
    obtain ⟨y,hy⟩ := hb.2.2.1 x
    obtain ⟨z,hz⟩ := ht.2.2.1 y
    exact ⟨z,by rw [add_comp,hz,hy]⟩
  refine ⟨⟨hb.1,hb.2.1.trans ht.2.1,ind,sat,?_⟩,?_⟩
  · rintro ⟨u,hu⟩
    apply hb.2.2.2.2
    refine ⟨u,fun f hf hz => hu f hf fun p hp => ?_⟩
    change f (fun i => coords (pairMap (B*A) p) (u i)) = 0
    rw [pair_comp B A (s.1.1.1 p hp)]
    exact hz _ (map_into s.1.1 A hp)
  · intro hj
    apply with_generic s.1.2.1
    intro K _ _ _ q hq
    have hh := (compare_joint s hq h.1 hj).trans
      (add_le_add le_rfl (mixed_bound s.1.1 hq hB))
    have : 2 + (r+1) ≤ 2 + r := by exact_mod_cast hh
    omega
end EAC.ResultI
end
