module
public import One10
@[expose] public section
noncomputable section
open Set Cardinal
namespace EAC.ResultI.Count.HP.Path
variable {n k : ℕ} {V : Set (Point n)} {A : Rows k n}
  {K : Type} [Field K] [Algebra ℂ K] {q : (Point n → ℂ) →ₐ[ℂ] K}

theorem joint_floor (hc : ClosedG V) (hq : Generic V q) (hf : Fold V) (hs : Sat A) :
    (k : Cardinal) ≤ (geom K).cRk (ran q Prod.fst ∪ mySet q A) := by
  let M := geom K
  obtain ⟨r,hr,B,D,C,he⟩ := complement hs
  let S := (ran q Prod.fst ∪ mySet q A) ∪ mySet q C
  have incl : ran q coords ⊆ M.closure S := by
    rintro _ ⟨(i|i),rfl⟩
    · exact M.subset_closure S (by simp [M,geom]) (Or.inl (Or.inl ⟨i,rfl⟩))
    have e : q (fun p => coords p (.inr i)) =
        q (fun p => monMap (B*A) p.2 i) * q (fun p => monMap (D*C) p.2 i) := by
      rw [← map_mul]
      apply q_zero hq
      intro p hp
      exact (congrFun (show p.2 = monMap (B*A) p.2 * monMap (D*C) p.2 by
        rw [← mon_plus _ _ (hc.1 p hp),he,mon_one]) i)
    rw [show M = geom K from rfl,geom,AlgebraicIndependent.matroid_closure_eq]
    apply (Subalgebra.mem_algebraicClosure _ _).mpr
    change IsAlgebraic _ (q (fun p => coords p (.inr i)))
    rw [e]
    exact (mon_alg hq A B hc.1 (subset_union_right.trans subset_union_left) i).mul
      (mon_alg hq C D hc.1 subset_union_right i)
  have hl := rank_low (F := coords) hc hq
    (fun i => ⟨_,_,Poly.x i,Poly.c 1,fun p _ => ⟨one_ne_zero,mul_one _⟩⟩) hf.1
  have hh : (n : Cardinal) ≤ M.cRk S :=
    hl.trans ((M.cRk_mono incl).trans (M.cRk_closure _).le)
  have hC : M.cRk (mySet q C) ≤ r :=
    (M.cRk_le_cardinalMk _).trans (mk_range_le.trans (mk_fin _).le)
  by_contra! h
  obtain ⟨a,ha⟩ := lt_aleph0.mp (h.trans natCast_lt_aleph0)
  rw [ha] at h
  have hb := hh.trans (le_add_self.trans (M.cRk_inter_add_cRk_union_le
    (ran q Prod.fst ∪ mySet q A) (mySet q C)))
  have hle : (n : Cardinal) ≤ a + (r : Cardinal) := hb.trans (add_le_add ha.le hC)
  have hk : a < k := by exact_mod_cast h
  have hn : n ≤ a + r := by exact_mod_cast hle
  omega

theorem factor_rank (hc : ClosedG V) (hi : Irred V) (hfree : Free V) (hq : Generic V q)
    (hf : Fold V) (hd : AddDim V 1) (hk : 0 < k) (hs : Sat A) :
    (k : Cardinal) ≤ (geom K).cRk (ran q (block A)) := by
  let M := geom K
  let X := ran q Prod.fst
  let Y := axSet q A ∪ mySet q A
  have hX : M.cRk (M.closure X) ≤ 1 := by
    rw [M.cRk_closure]
    simpa using rank_bound (d := 1) hq hd.2
  let j : Fin k := ⟨0,hk⟩
  have hS : AtLeast (imageClosure V A) Prod.fst 1 := by
    refine ⟨⟨fun _ => j, fun _ _ _ => Subsingleton.elim _ _⟩,?_⟩
    intro g hg hz t
    have he := (hg.path (fun u _ => u) (fun _ => UP.x)).ext_on (UP.c 0)
      (infinite_coordinate (image_irred hc hi A) (image_free hc hfree hs) j)
      (by rintro _ ⟨p,hp,rfl⟩; exact hz p hp)
    rw [show t = fun _ => t 0 by funext i; rw [Subsingleton.elim i 0]]
    exact he _
  have hl : (↑(1 : ℕ) : Cardinal) ≤ M.cRk (M.closure X ∩ Y) :=
    (projected_low hc hq hS).trans (M.cRk_mono
      (subset_inter (additive_span q A) subset_union_left))
  have hJ : (k : Cardinal) ≤ M.cRk (M.closure X ∪ Y) :=
    (joint_floor hc hq hf hs).trans (M.cRk_mono
      (union_subset_union (M.subset_closure X (by simp [M,geom])) subset_union_right))
  change (k : Cardinal) ≤ M.cRk (ran q (fun p => coords (pairMap A p)))
  rw [ran_pair]
  by_contra! h
  obtain ⟨b,hb⟩ := lt_aleph0.mp (h.trans natCast_lt_aleph0)
  have he := (add_le_add hl hJ).trans ((M.cRk_inter_add_cRk_union_le _ _).trans
    (add_le_add hX hb.le))
  rw [hb] at h
  have hk' : b < k := by exact_mod_cast h
  have he' : 1 + k ≤ 1 + b := by exact_mod_cast he
  omega

/-- The surviving factor need not supply a separate rotundity certificate. -/
theorem factor_rotund (hc : ClosedG V) (hi : Irred V) (hfree : Free V)
    (hf : Fold V) (hd : AddDim V 1) : Rotund V := by
  intro k hk _ A ha
  obtain ⟨S,hs,U,m,hm,he⟩ := saturate_rows ha
  apply with_generic hi
  intro K _ _ _ q hq
  exact rank_high hq ((factor_rank hc hi hfree hq hf hd hk hs).trans
    (((geom K).cRk_mono (block_span hc hq A S U m hm he)).trans ((geom K).cRk_closure _).le))
end EAC.ResultI.Count.HP.Path
end
