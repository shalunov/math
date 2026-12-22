module
public import SparseInternalMetric
public import RootSubdivisionIdentity
public import ValencyDiagonalCore

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.BlockIncidence.InternalSparse.SparseContextLower
open SimpleGraph SimpleGraph.Walk SparseConnector InternalMetric
open OrdinaryBlocks SplitCompletion UniformSubdivision

noncomputable section

section Branch

variable {V P : Type u} (G : SimpleGraph V)

def universalPads (p : P) : PaddedFan V P := some (.inr (p,false))

theorem universalPads_injective : Function.Injective (universalPads (V := V) (P := P)) :=
  fun _ _ h => congrArg Prod.fst (Sum.inr.inj (Option.some.inj h))

theorem pad_universal (p : P) (x : PaddedFan V P) (h : x ≠ universalPads p) :
    (paddedFan G P).Adj x (universalPads p) := by
  rcases x with (_|(x|x))
  · exact trivial
  · exact Sum.inl_ne_inr
  · exact fun he => h (congrArg some he)

theorem pad_avoids [Infinite P] (F : Set (PaddedFan V P)) (hf : F.Finite) :
    ∃ p : P, universalPads p ∉ F := by
  obtain ⟨_,⟨p,rfl⟩,h⟩ := (Set.infinite_range_of_injective
    (universalPads_injective (V := V) (P := P))).exists_notMem_finite hf
  exact ⟨p,h⟩

theorem paddedFan_dist (x y : PaddedFan V P) : (paddedFan G P).edist x y ≤ 2 := by
  by_cases hxy : x = y
  · subst y; rw [edist_self]; exact zero_le
  by_cases hx : x = none
  · subst x
    rcases y with (_|y)
    · exact (hxy rfl).elim
    · rw [edist_eq_one_iff_adj.mpr (show (paddedFan G P).Adj none (some y) from trivial)]
      decide
  by_cases hy : y = none
  · subst y
    rw [edist_comm]
    rcases x with (_|x)
    · exact (hx rfl).elim
    · rw [edist_eq_one_iff_adj.mpr (show (paddedFan G P).Adj none (some x) from trivial)]
      decide
  have h₁ : (paddedFan G P).Adj x none := by cases x; contradiction; trivial
  have h₂ : (paddedFan G P).Adj none y := by cases y; contradiction; trivial
  exact (Walk.cons h₁ (Walk.cons h₂ .nil)).edist_le

theorem paddedFan_nonsep (hP : ℵ₀ ≤ Cardinal.mk P) : Nonseparable (paddedFan G P) := by
  let := Cardinal.infinite_iff.mpr hP
  let p : P := Classical.choice (Infinite.nonempty P)
  refine ⟨⟨none,universalPads p,trivial⟩,fun {_ _} _ _ => ?_,fun {x y z} _ _ hx hy => ?_⟩
  · exact reachable_of_edist_ne_top (fun he => (paddedFan_dist G _ _).not_gt
      (by rw [he]; decide))
  · obtain ⟨p,hp⟩ := pad_avoids ({x,y,z} : Set (PaddedFan V P)) (((Set.finite_singleton z).insert y).insert x)
    have hxp : x ≠ universalPads p := fun h => hp (Or.inl h.symm)
    have hyp : y ≠ universalPads p := fun h => hp (Or.inr (Or.inl h.symm))
    have hzp : universalPads p ≠ z := fun h => hp (Or.inr (Or.inr h))
    have hA : (restrictEdges (paddedFan G P) (· ≠ z)).Adj x (universalPads p) :=
      ⟨pad_universal G p x hxp,hx,hzp⟩
    have hB : (restrictEdges (paddedFan G P) (· ≠ z)).Adj (universalPads p) y :=
      ⟨(pad_universal G p y hyp).symm,hzp,hy⟩
    exact hA.reachable.trans hB.reachable

theorem paddedFan_profile {κ : Cardinal.{u}} (hP : ℵ₀ ≤ Cardinal.mk P)
    (hV : Cardinal.mk V ≤ Cardinal.mk P) (hcap : Cardinal.mk P < κ) :
    BlockProfile κ (paddedFan G P) := by
  have hsize := (Cardinal.mk_subtype_le (paddedFan G P).support).trans_eq (mk_paddedFan P hP hV)
  refine ⟨hsize.trans_lt hcap,fun x y => ?_,fun _ x => ?_⟩
  · exact (edist_induce_support_eq _ x y).trans_le (paddedFan_dist G x.val y.val)
  · exact (valency_induce_support_eq _ x).trans_ge ((valency_paddedFan G P hP hV x.val).symm ▸ hP)

end Branch

section Fork

variable {I : Type u} {V P : I → Type u} (F : ∀ i, SimpleGraph (V i))

def belongs (i : I) : RootFork V P → Prop
  | none => False
  | some q => q.1 = i

theorem fork_bridge (i : I) : (forkGraph F P).IsBridge s(hub V P i,none) := by
  apply bridge_of_unique_cut (a := hub V P i) (b := none) (belongs i) (by rfl) (by exact id)
  rintro (_|⟨j,x⟩) (_|⟨k,y⟩) h hx hy
  · exact hx.elim
  · exact hx.elim
  · change j = i at hx
    change x = none at h
    subst j
    subst x
    rfl
  · change j = i at hx
    change ¬ k = i at hy
    have hl : ∃ e : j = k, (paddedFan (F k) (P k)).Adj
      ((congrArg (fun k => PaddedFan (V k) (P k)) e) ▸ x) y := h
    exact (hy (hl.choose.symm.trans hx)).elim

theorem fork_nonbridge_inside {x y : RootFork V P} (h : (forkGraph F P).Adj x y)
    (hn : ¬(forkGraph F P).IsBridge s(x,y)) :
    ∃ (i : I) (p q : PaddedFan (V i) (P i)), x = intoFork F P i p ∧ y = intoFork F P i q := by
  rcases x with (_|⟨i,x⟩) <;> rcases y with (_|⟨j,y⟩)
  · exact h.elim
  · change y = none at h
    subst y
    rw [Sym2.eq_swap] at hn
    exact (hn (fork_bridge F j)).elim
  · change x = none at h
    subst x
    exact (hn (fork_bridge F i)).elim
  · have hh : ∃ e : i = j, (paddedFan (F j) (P j)).Adj
      ((congrArg (fun k => PaddedFan (V k) (P k)) e) ▸ x) y := h
    obtain ⟨rfl,_⟩ := hh
    exact ⟨i,x,y,rfl,rfl⟩

theorem nontrivial_fork_block_in_branch
    {K : SimpleGraph (RootFork V P)} (hK : IsMaximalBlock (forkGraph F P) K)
    (hn : Nontrivial K.edgeSet) :
    ∃ i : I, K.support ⊆ Set.range (intoFork F P i) := by
  have hNo (x y : RootFork V P) (h : K.Adj x y) : ¬ (forkGraph F P).IsBridge s(x,y) := by
    obtain ⟨b,rfl⟩ := (maximal_iff_piece (forkGraph F P) K).mp hK
    exact nontrivial_tag_no_bridge hn s(x,y) h
  have he {x y : RootFork V P} (h : K.Adj x y) :=
    fork_nonbridge_inside F (hK.1 h) (hNo x y h)
  obtain ⟨x,y,hxy⟩ := hK.2.1.hasEdge
  obtain ⟨i,p,_,hp,_⟩ := he hxy
  refine ⟨i,fun z hz => ?_⟩
  obtain ⟨p'⟩ := hK.2.1.connected hxy.left_mem_support hz
  have hWalk {x y : RootFork V P} (w : K.Walk x y)
      (hin : x ∈ Set.range (intoFork F P i)) : y ∈ Set.range (intoFork F P i) := by
    induction w with
    | nil => exact hin
    | @cons x y z h w ih =>
      obtain ⟨j,p,q,hp,hq⟩ := he h
      obtain ⟨k,hk⟩ := hin
      have hh : i = j := congrArg Sigma.fst (Option.some.inj (hk.trans hp))
      subst j
      exact ih ⟨q,hq.symm⟩
  exact hWalk p' ⟨p,hp.symm⟩

theorem fork_goodBlocks {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (hInf : ∀ i, ℵ₀ ≤ Cardinal.mk (P i))
    (hV : ∀ i, Cardinal.mk (V i) ≤ Cardinal.mk (P i))
    (hCap : ∀ i, Cardinal.mk (P i) < κ) : GoodBlocks κ (forkGraph F P) := by
  intro K hK
  by_cases hn : Nontrivial K.edgeSet
  · obtain ⟨i,hi⟩ := nontrivial_fork_block_in_branch F hK hn
    let f := intoFork F P i
    have hMax := maximalBlock_comap_of_support_range f hi hK
    have heq : K.comap f = paddedFan (F i) (P i) :=
      hMax.1.antisymm (hMax.2.2 _ le_rfl hMax.1 (paddedFan_nonsep (F i) (hInf i)))
    have hMap : (K.comap f).map f.toEmbedding = K := map_eq_of_support_range f.toEmbedding hi
    rw [← hMap,heq]
    exact blockProfile_of_iso (supportGraphMapIso _ _) (paddedFan_profile _ (hInf i) (hV i) (hCap i))
  · exact trivialBlock_profile hκ hK.2.1 (not_nontrivial_iff_subsingleton.mp hn)

end Fork

section Readout

variable {I : Type u} [Nonempty I] {κ : Cardinal.{u}} {b : I → Cardinal.{u}}
    (hκ : κ.IsSingular) (s : Scales I κ b)

def sparsePack (X : Tuple b) : InternalSparseBase κ := by
  have hBlocks : GoodBlocks κ (pack s X).base.graph := good_of_iso (packIso s X)
    (fork_goodBlocks (fun i => (X i).graph) (singular_aleph0_lt hκ)
      (fun i => (s.infinite i).trans_eq (Cardinal.mk_out _).symm)
      (fun i => (X i).cardVertsLe.trans_eq (Cardinal.mk_out _).symm)
      (fun i => (Cardinal.mk_out (b i)).trans_lt (s.below i)))
  exact ⟨⟨(pack s X).base,packDegree s X⟩,packSize s X,packConnected s X,
    fun K hK => ⟨(hBlocks K hK).size,(hBlocks K hK).diameter⟩,internalMin_of_good hBlocks⟩

include s in
theorem sparse_internal_arbitrary_isometric_product_lower (n : ℕ) (q : Cardinal.{u})
    (h : CofinalAt
      (fun (G : InternalSparseBase κ) (H : GraphCode κ) =>
        UnrootedValMode true (subdivideGraphCode hκ.aleph0_le n G.val.val) H) q) :
    rootLoss κ (Order.cof (Tuple b)) ≤ q := by
  let : Nonempty (Tuple b) := ⟨fun _ => ⟨∅,⊥⟩⟩
  apply ((unrooted_from_isometric_joint s.lambdaInfinite (packUniform n s)
    (uni_val_root_uniform_isometric n s)).2 q).mpr
  apply cofinalAt_of_coding (sparsePack hκ s) id _ q h
  intro X H hf
  let P := (pack s X).base
  let M := subdivideGraphCodeIso hκ.aleph0_le n P
  obtain ⟨e,_⟩ := packUniform_subdivOf n s X
  let E := M.comp e.symm
  obtain ⟨f,hv,hd⟩ := hf
  refine ⟨f.comp E.toEmbedding,fun x => (valency_iso E x).trans (hv (E x)),fun ht x y => ?_⟩
  exact ((hd ht) (E x) (E y)).trans (preservesEDist_of_iso E x y)

end Readout

#print axioms fork_goodBlocks
#print axioms sparsePack
#print axioms sparse_internal_arbitrary_isometric_product_lower

abbrev κω : Cardinal.{u} := ℵ_ (Ordinal.omega0 : Ordinal.{u})

def omegaScale (k : ℕ) (i : ULift.{u} ℕ) : Cardinal.{u} :=
  ℵ_ ((k+1+i.down : ℕ) : Ordinal.{u})

abbrev OmegaTuple (k : ℕ) := Tuple (omegaScale.{u} k)

def sparseTailNumber : Cardinal.{u} := ⨅ k : ℕ, Order.cof (OmegaTuple.{u} k)

theorem omegaScale_lt (k : ℕ) (i : ULift.{u} ℕ) : omegaScale k i < κω :=
  Cardinal.aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 _)

theorem omegaScale_cofinal (k : ℕ) : (⨆ i : ULift.{u} ℕ, omegaScale k i) = κω := by
  apply le_antisymm (ciSup_le' fun i => (omegaScale_lt k i).le)
  have hl : (κω : Cardinal.{u}) =
      ⨆ a : Set.Iio (Ordinal.omega0 : Ordinal.{u}), ℵ_ a.val :=
    Cardinal.aleph_limit Ordinal.isSuccLimit_omega0
  rw [hl]
  apply ciSup_le'
  intro j
  obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp j.property
  rw [hn]
  have h : ℵ_ (n : Ordinal.{u}) ≤ omegaScale k (ULift.up n) :=
    Cardinal.aleph_le_aleph.mpr (by simp)
  exact h.trans (le_ciSup Cardinal.bddAbove_of_small (ULift.up n))

theorem omegaScale_of_lt {q : Cardinal.{u}} (hq : q < κω) (k : ℕ) :
    ∃ i : ULift.{u} ℕ, q < omegaScale k i :=
  exists_lt_of_lt_ciSup' (hq.trans_le (omegaScale_cofinal k).ge)

theorem omegaScales (k : ℕ) : Scales (ULift.{u} ℕ) (κω : Cardinal.{u}) (omegaScale k) where
  lambdaInfinite := Cardinal.isSingular_aleph_omega0.aleph0_le
  infinite := fun i => Cardinal.aleph0_le_aleph _
  below := omegaScale_lt k
  indexSmall := fun i => (show Cardinal.mk (ULift.{u} ℕ) = ℵ₀ by simp).trans_le
    (Cardinal.aleph0_le_aleph _)
  cofinal := omegaScale_cofinal k

theorem finiteAleph_of_between {c : Cardinal.{u}} (h₀ : ℵ₀ ≤ c) (h : c < κω) :
    ∃ i : ℕ, ℵ_ (i : Ordinal.{u}) = c := by
  obtain ⟨j,hj⟩ := omegaScale_of_lt h 0
  have hList (n : ℕ) : c ≤ ℵ_ (n : Ordinal.{u}) → ∃ i : ℕ, ℵ_ (i : Ordinal.{u}) = c := by
    induction n with
    | zero => intro he; exact ⟨0, le_antisymm (by simpa using h₀) he⟩
    | succ n ih =>
      intro he
      rcases lt_or_eq_of_le he with lt|eq
      · apply ih
        apply Order.le_of_lt_succ
        rw [Cardinal.succ_aleph,← Nat.cast_succ]
        exact lt
      · exact ⟨n+1,eq.symm⟩
  exact hList (0+1+j.down) hj.le

/-- The numeric tails are exactly the fully retained successor-cardinal
tails at each threshold aleph_(k+1), not just subfamilies of scales. -/
theorem omegaScale_range (k : ℕ) :
    Set.range (omegaScale.{u} k) =
      {b | ℵ_ ((k+1 : ℕ) : Ordinal.{u}) ≤ b ∧ b < (κω : Cardinal.{u}) ∧
        b ∈ Set.range (Order.succ : Cardinal.{u} → Cardinal.{u})} := by
  ext c
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨Cardinal.aleph_le_aleph.mpr (by simp),omegaScale_lt k i,?_⟩
    refine ⟨ℵ_ ((k+i.down : ℕ) : Ordinal.{u}),?_⟩
    rw [Cardinal.succ_aleph,← Nat.cast_succ]
    exact congrArg (fun n : ℕ => ℵ_ (n : Ordinal.{u})) (by omega)
  · rintro ⟨h₀,hc,-⟩
    obtain ⟨j,he⟩ := finiteAleph_of_between ((Cardinal.aleph0_le_aleph _).trans h₀) hc
    rw [← he] at h₀
    have hj : k+1 ≤ j := by exact_mod_cast Cardinal.aleph_le_aleph.mp h₀
    refine ⟨ULift.up (j-(k+1)),?_⟩
    unfold omegaScale
    rw [show k+1+(j-(k+1)) = j by omega,he]

theorem omegaScale_injective (k : ℕ) : Function.Injective (omegaScale.{u} k) := by
  intro x y h
  apply ULift.ext
  have hr : ((k+1+x.down : ℕ) : Ordinal.{u}) = ((k+1+y.down : ℕ) : Ordinal.{u}) :=
    le_antisymm (Cardinal.aleph_le_aleph.mp h.le) (Cardinal.aleph_le_aleph.mp h.ge)
  exact Nat.add_left_cancel (by exact_mod_cast hr)

#print axioms omegaScale_range

theorem sparseTail_le (k : ℕ) : (sparseTailNumber : Cardinal.{u}) ≤ Order.cof (OmegaTuple k) :=
  ciInf_le' _ k

theorem sparseTail_dichotomy : (sparseTailNumber : Cardinal.{u}) = 1 ∨ (κω : Cardinal.{u}) < (sparseTailNumber : Cardinal.{u}) := by
  classical
  by_cases h : ∃ k : ℕ, ∀ i : ULift.{u} ℕ, ordinaryHostNumber (omegaScale k i) = 1
  · obtain ⟨k,hk⟩ := h
    let U (i : ULift.{u} ℕ) := ((Order.cof_eq_one_iff (α := GraphCode (omegaScale k i))).mp (hk i)).choose
    have htop : Order.cof (OmegaTuple k) = 1 :=
      Order.cof_eq_one_iff.mpr ⟨U,fun X i =>
        ((Order.cof_eq_one_iff (α := GraphCode (omegaScale k i))).mp (hk i)).choose_spec (X i)⟩
    have hOne (j : ℕ) : 1 ≤ Order.cof (OmegaTuple.{u} j) := by
      let : Nonempty (OmegaTuple.{u} j) := ⟨fun _ => ⟨∅,⊥⟩⟩
      exact Cardinal.one_le_iff_ne_zero.mpr Order.cof_ne_zero
    exact Or.inl (le_antisymm ((sparseTail_le k).trans_eq htop) (le_ciInf hOne))
  · right
    obtain ⟨k,hk⟩ := ciInf_mem (fun k => Order.cof (OmegaTuple.{u} k))
    change (κω : Cardinal.{u}) < (⨅ k : ℕ, Order.cof (OmegaTuple.{u} k))
    rw [← hk]
    apply diagonal_product (omegaScale k) (omegaScales k).infinite
    intro d hd
    obtain ⟨i,hi⟩ := omegaScale_of_lt hd k
    have hbad : ¬∀ j : ULift.{u} ℕ, ordinaryHostNumber (omegaScale (k+i.down) j) = 1 :=
      fun H => h ⟨k+i.down,H⟩
    push Not at hbad
    obtain ⟨j,hj⟩ := hbad
    let p : ULift.{u} ℕ := ⟨i.down+j.down⟩
    have heq : omegaScale k p = omegaScale (k+i.down) j := by
      unfold omegaScale
      apply congrArg Cardinal.aleph
      exact congrArg (fun n : ℕ => (n : Ordinal.{u}))
        (show k+1+(i.down+j.down) = k+i.down+1+j.down by omega)
    refine ⟨p,hi.trans_le ?_,?_⟩
    · apply Cardinal.aleph_le_aleph.mpr
      simp [p]
    · rw [heq]
      exact (one_le_ordinaryHostNumber _).lt_of_ne hj.symm

theorem sparse_internal_arbitrary_C_lower (n : ℕ) (q : Cardinal.{u})
    (h : CofinalAt
      (fun (G : InternalSparseBase (κω : Cardinal.{u})) (H : GraphCode (κω : Cardinal.{u})) =>
        UnrootedValMode true (subdivideGraphCode Cardinal.isSingular_aleph_omega0.aleph0_le n G.val.val) H) q) :
    (sparseTailNumber : Cardinal.{u}) ≤ q := by
  obtain ⟨k,hk⟩ := ciInf_mem (fun k => Order.cof (OmegaTuple.{u} k))
  have hRead := sparse_internal_arbitrary_isometric_product_lower
    Cardinal.isSingular_aleph_omega0 (omegaScales k) n q h
  rw [show Order.cof (Tuple (omegaScale.{u} k)) = sparseTailNumber from hk] at hRead
  rcases (sparseTail_dichotomy : (sparseTailNumber : Cardinal.{u}) = 1 ∨ (κω : Cardinal.{u}) < (sparseTailNumber : Cardinal.{u})) with h1|hbig
  · rw [h1,rootLoss,ite_eq_left (show (1 : Cardinal.{u}) ≤ κω from
      (by simp : (1 : Cardinal.{u}) ≤ ℵ₀).trans Cardinal.isSingular_aleph_omega0.aleph0_le)] at hRead
    exact h1.symm ▸ hRead
  · simpa [rootLoss,not_le_of_gt hbig] using hRead

theorem sparse_ordinary_arbitrary_C_lower (n : ℕ) (q : Cardinal.{u})
    (h : CofinalAt
      (fun (G : OrdinaryBlocks.OrdinarySparseBase (κω : Cardinal.{u})) (H : GraphCode (κω : Cardinal.{u})) =>
        UnrootedValMode true (subdivideGraphCode Cardinal.isSingular_aleph_omega0.aleph0_le n G.val.val) H) q) :
    (sparseTailNumber : Cardinal.{u}) ≤ q := by
  apply sparse_internal_arbitrary_C_lower n q
  apply cofinalAt_of_coding (fun G : InternalSparseBase (κω : Cardinal.{u}) =>
    (⟨G.val,G.property.1,G.property.2.1,G.property.2.2.1⟩ :
      OrdinaryBlocks.OrdinarySparseBase (κω : Cardinal.{u})))
      id (fun _ _ hh => hh) q h

#print axioms sparseTail_dichotomy
#print axioms sparse_internal_arbitrary_C_lower
#print axioms sparse_ordinary_arbitrary_C_lower

end
end IU.Root.BlockIncidence.InternalSparse.SparseContextLower
