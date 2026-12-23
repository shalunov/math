module
public import BlockUnfoldingExact
public import SingularValencyGlobalExact
public import EarlierFiniteBudget

@[expose] public section
open scoped Cardinal
open SimpleGraph SimpleGraph.Walk
universe u
namespace IU.Root.MainSingularValency
open IU.ValencyUpper IU.ValencyUpper.EarlierFiniteBudget DegreeThreshold OneCut
open BlockIncidence BlockIncidence.ForestHost BlockIncidence.PacketCut
open BlockIncidence.PacketTheorem BlockIncidence.InternalSparse.ConnectedRealLower
noncomputable section


/-- A rooted collection of connected acyclic components has at most one
earlier neighbor per vertex in the lexicographic depth order. -/
theorem forest_earlier_finite {V : Type u} {G : SimpleGraph V} (hF : CycleFree G) :
    IU.ValencyUpper.EarlierFiniteBudget.EarlierFinite G := by
  classical
  let C := G.ConnectedComponent
  let X (i : C) := (↑i.supp : Type u)
  let A (i : C) : SimpleGraph (X i) := i.toSimpleGraph
  let D := sigmaGraph A
  let f : G ≃g D := componentIso G
  let a (i : C) : X i := (Connected.nonempty i.connected_toSimpleGraph).some
  have ha (i : C) : CycleFree (A i) := induced_cycleFree hF (SimpleGraph.Embedding.induce i.supp)
  let P (i : C) : ParentRelation (X i) :=
    rootOrientation (A i) (a i) i.connected_toSimpleGraph.preconnected (fun _ => True)
  have orient (i : C) {x y : X i} (h : (A i).Adj x y) :
      (P i).R x y ∨ (P i).R y x :=
    full_root_edge_direction (A i) (a i) i.connected_toSimpleGraph.preconnected (ha i) h
  let d (p : Σ i,X i) : ℕ := (P p.1).rank p.2
  let s : ℕ × V → ℕ × V → Prop := Prod.Lex (· < ·) WellOrderingRel
  let r : V → V → Prop := InvImage s (fun x => (d (f x),x))
  let e : r ↪r s := ⟨⟨fun x => (d (f x),x),fun _ _ h => congrArg Prod.snd h⟩,Iff.rfl⟩
  have hi : IsWellOrder (ℕ × V) s := by dsimp [s]; infer_instance
  refine ⟨r,e.isWellOrder,fun x => Set.Subsingleton.finite ?_⟩
  have below {x y : V} (h : G.Adj x y ∧ r y x) :
      d (f y) < d (f x) := by
    have ha' := f.toHom.map_adj h.1
    have hr : s (d (f y),y) (d (f x),x) := h.2
    rcases Prod.lex_def.mp hr with hr|⟨he,_⟩
    · exact hr
    · generalize hx : f x = xx at ha' he
      generalize hy : f y = yy at ha' he
      rcases xx with ⟨i,z⟩
      rcases yy with ⟨j,w⟩
      have hj : i = j := (show ∃ hij : i = j, (A j).Adj
        (cast (congrArg X hij) z) w from ha').choose
      subst j
      have hzw : (A i).Adj z w := (sigmaGraphIn A i).map_adj_iff.mp ha'
      rcases orient i hzw with hk|hk
      · exact ((P i).raises hk).ne he.symm |>.elim
      · exact ((P i).raises hk).ne he |>.elim
  intro y hy z hz
  have hDy := below hy
  have hDz := below hz
  have hy' := f.toHom.map_adj hy.1
  have hz' := f.toHom.map_adj hz.1
  apply f.injective
  generalize hx : f x = xx at hy' hz' hDy hDz
  generalize hy'': f y = yy at hy' hDy ⊢
  generalize hz'': f z = zz at hz' hDz ⊢
  rcases xx with ⟨i,x'⟩
  rcases yy with ⟨j,y'⟩
  rcases zz with ⟨k,z'⟩
  have h₁ : i = j := (show ∃ he : i = j, (A j).Adj (cast (congrArg X he) x') y' from hy').choose
  have h₂ : i = k := (show ∃ he : i = k, (A k).Adj (cast (congrArg X he) x') z' from hz').choose
  subst j
  subst k
  have per {t : X i} (hAdj : D.Adj ⟨i,x'⟩ ⟨i,t⟩)
      (hDepth : d ⟨i,t⟩ < d ⟨i,x'⟩) : (P i).R t x' := by
    rcases orient i ((sigmaGraphIn A i).map_adj_iff.mp hAdj) with h|h
    · exact ((P i).raises h).not_gt hDepth |>.elim
    · exact h
  exact congrArg (Sigma.mk i) ((P i).unique (per hy' hDy) (per hz' hDz))

/-- The actual decorated binary tests are trees, not just finite-valent
graphs. Along each edge its two ends have different heights. -/
def rayDepth {s : ℕ → Bool} : RayVertex.{u} s → ℕ
  | .spine n => n+n
  | .leaf n _ => n+n+1

theorem ray_parent_unique {s : ℕ → Bool} {x y z : RayVertex.{u} s}
    (hy : (DecoratedRay s).Adj x y) (hz : (DecoratedRay s).Adj x z)
    (hdy : rayDepth y ≤ rayDepth x) (hdz : rayDepth z ≤ rayDepth x) : y = z := by
  cases x <;> cases y <;> cases z <;>
  simp only [rayDepth,DecoratedRay] at hy hz hdy hdz
  all_goals
    first | (exfalso; omega) | (apply congrArg RayVertex.spine; omega)

theorem decorated_ray_forest (s : ℕ → Bool) : CycleFree (DecoratedRay.{u} s) := by
  classical
  intro x p hp
  have hs : p.support.toFinset.Nonempty := ⟨x,List.mem_toFinset.mpr p.start_mem_support⟩
  obtain ⟨m,hm,hMax⟩ := Finset.exists_max_image p.support.toFinset rayDepth hs
  have hm' := List.mem_toFinset.mp hm
  let r := p.rotate m hm'
  have hr : r.IsCycle := hp.rotate hm'
  have hS : r.snd ∈ p.support := (mem_support_rotate_iff p m hm').mp
    (r.getVert_mem_support 1)
  have hP : r.penultimate ∈ p.support := (mem_support_rotate_iff p m hm').mp
    (r.getVert_mem_support (r.length-1))
  exact hr.snd_ne_penultimate (ray_parent_unique (r.adj_snd hr.not_nil)
    (r.adj_penultimate hr.not_nil).symm (hMax _ (List.mem_toFinset.mpr hS))
    (hMax _ (List.mem_toFinset.mpr hP)))

#print axioms forest_earlier_finite
#print axioms decorated_ray_forest

abbrev lambdaOmega : Cardinal.{u} := ℵ_ (Ordinal.omega0 : Ordinal.{u})
abbrev E : Cardinal.{u} := GlobalValency.ExceptionalMinimum lambdaOmega ℵ₀ lambdaOmega
abbrev C : Cardinal.{u} := ordinaryWrhoTailMinimum lambdaOmega

theorem omegaSingular : (lambdaOmega : Cardinal.{u}).IsSingular :=
  Cardinal.isSingular_aleph_omega0

theorem omegaStrict : ℵ₀ < (lambdaOmega : Cardinal.{u}) :=
  (omegaSingular : (lambdaOmega : Cardinal.{u}).IsSingular).aleph0_le.lt_of_ne
    (fun h => Cardinal.not_isSingular_aleph0 (h.symm ▸ omegaSingular))

theorem forest_E_upper : ForestCover (lambdaOmega : Cardinal.{u}) E := by
  apply (uni_val_unroll_weak_tree_clause omegaSingular).mpr
  let Z : Type u := (((2 : Cardinal.{u}) ^ ℵ₀).ord.ToType)
  refine cofinalAt_of_coding
    (S := fun (G : EarlierFiniteCapped (lambdaOmega : Cardinal.{u}))
      (H : WrhoCappedCode lambdaOmega) =>
        ∃ f : G.val.val.graph ↪g H.val.graph, PreservesValency G.val.val.graph H.val.graph f)
    (fun G : TreeCode (lambdaOmega : Cardinal.{u}) =>
      (⟨⟨G.val.val.val,G.val.val.property⟩,forest_earlier_finite G.val.property⟩ :
        EarlierFiniteCapped lambdaOmega))
    (fun H : WrhoCappedCode (lambdaOmega : Cardinal.{u}) => H.val)
    ?_ E ?_
  · intro G H hh
    obtain ⟨f,hf⟩ := hh
    exact ⟨f.toHom,f.injective,hf⟩
  · exact finiteEarlier_E_aleph_omega Z (Cardinal.mk_ord_toType _)

theorem forest_E_lower {q : Cardinal.{u}} (h : ForestCover lambdaOmega q) : E ≤ q := by
  let R (S : SmallSubset BinaryCode.{u} lambdaOmega) := GlobalValency.wrhoRayPacket omegaStrict le_rfl S
  let P (S : SmallSubset BinaryCode.{u} lambdaOmega) : ForestCode lambdaOmega :=
    ⟨(R S).val,induced_cycleFree
      (sigma_cycleFree (fun s : S.val => DecoratedRay.{u} s.val.down)
        (fun s => decorated_ray_forest s.val.down))
      (GraphCode.normalIso (rays S)
        (GlobalValency.rays_size_even_finite omegaStrict.le le_rfl S)).symm.toEmbedding⟩
  apply GlobalValency.exceptional_readout_lower
  apply cofinalAt_of_coding P (fun H : ForestCode lambdaOmega =>
    (⟨RealizedRayCodes H.val.val.graph,
      (mk_realizedRayCodes_le _).trans H.val.val.cardVertsLe⟩ : SmallSubset BinaryCode lambdaOmega)) _ q h
  intro S H hh
  obtain ⟨f,hv,_⟩ := hh
  exact GlobalValency.wrho_ray_read omegaStrict le_rfl S H.val
    ⟨f,hv,fun h => Bool.noConfusion h⟩

theorem forest_E_exact (q : Cardinal.{u}) : ForestCover lambdaOmega q ↔ E ≤ q := by
  refine ⟨forest_E_lower,fun h => ?_⟩
  obtain ⟨S,hs,hc⟩ := (forest_E_upper : ForestCover lambdaOmega E)
  exact ⟨S,hs.trans h,hc⟩

theorem countable_block_E_exact (q : Cardinal.{u}) : BlockCover lambdaOmega q ↔ E ≤ q :=
  ((uni_val_unroll lambdaOmega q omegaSingular).2).symm.trans (forest_E_exact q)

theorem all_as_W (q : Cardinal.{u}) : AllInternalCover lambdaOmega q ↔
    GlobalValency.WCover lambdaOmega lambdaOmega q := by
  constructor
  · exact cofinalAt_of_coding (fun G : GlobalValency.WGuest lambdaOmega lambdaOmega => G.val)
      id (fun _ _ h => h) q
  · intro h
    apply cofinalAt_of_coding (fun G : CappedGraph lambdaOmega =>
      (⟨G,?_⟩ : GlobalValency.WGuest lambdaOmega lambdaOmega)) id _ q h
    · exact fun _ _ hh => hh
    · let S (x : G.val.verts) : Set G.val.verts :=
        {y | (countableDegreeGraph G.val.graph).Reachable x y}
      have hS : UpperWrhoExceptional G.val.graph ⊆ Set.range S := by
        rintro T ⟨⟨x,_,h⟩,_⟩
        exact ⟨x,h.symm⟩
      exact (Cardinal.mk_le_mk_of_subset hS).trans (Cardinal.mk_range_le.trans G.val.cardVertsLe)

theorem all_exact (q : Cardinal.{u}) : AllInternalCover lambdaOmega q ↔ max E C ≤ q := by
  rw [max_comm]
  exact (all_as_W q).trans (GlobalValency.wrho_exact_all_budgets lambdaOmega q le_rfl)

theorem real_catalogue_one_iff : (E : Cardinal.{u}) ≤ 1 ↔
    (2 : Cardinal.{u}) ^ ℵ₀ < lambdaOmega := by
  let Z : Type u := (((2 : Cardinal.{u}) ^ ℵ₀).ord.ToType)
  have hZ : Cardinal.mk Z = (2 : Cardinal.{u}) ^ ℵ₀ := Cardinal.mk_ord_toType _
  have hLam : ℵ₀ ≤ (lambdaOmega : Cardinal.{u}) := omegaStrict.le
  constructor
  · intro hE
    have h := wrhoRealCoverNumber_attained Z (κ := lambdaOmega) le_rfl
    obtain ⟨S,hS,hCov⟩ := h
    have ht : (S : Set (SmallSubset Z lambdaOmega)).Subsingleton :=
      Cardinal.mk_le_one_iff_set_subsingleton.mp (hS.trans hE)
    obtain ⟨a,ha,_⟩ := hCov ⟨∅,by simp⟩
    have hu : a.val = Set.univ := by
      apply Set.eq_univ_of_forall
      intro z
      obtain ⟨b,hb,hsub⟩ := hCov ⟨{z},by
        exact (Cardinal.mk_singleton z).trans_le ((by simp : (1 : Cardinal.{u}) ≤ ℵ₀).trans hLam)⟩
      exact ht hb ha ▸ hsub (Set.mem_singleton z)
    have hSmall : (2 : Cardinal.{u}) ^ ℵ₀ ≤ lambdaOmega := by
      rw [← hZ,← Cardinal.mk_univ (α := Z),← hu]
      exact a.property
    exact hSmall.lt_of_ne (two_power_ne_finite_successor_sup ℵ₀ lambdaOmega le_rfl wrho_ladder_at_omega)
  · intro h
    let a : SmallSubset Z lambdaOmega := ⟨Set.univ,Cardinal.mk_univ.trans_le (hZ.trans_le h.le)⟩
    apply csInf_le (OrderBot.bddBelow _)
    exact ⟨{a},(Cardinal.mk_singleton a).le,fun S => ⟨a,Set.mem_singleton a,Set.subset_univ _⟩⟩

#print axioms forest_E_exact
#print axioms countable_block_E_exact
#print axioms all_exact
#print axioms real_catalogue_one_iff

def EventualOrdinary : Prop :=
  ∃ n : ℕ, ∀ m : ℕ, n ≤ m → ordinaryHostNumber (ℵ_ (m : Ordinal.{u})) = 1

theorem tail_one_iff : (C : Cardinal.{u}) ≤ 1 ↔ EventualOrdinary.{u} := by
  classical
  constructor
  · intro hC
    have hc : (C : Cardinal.{u}) = 1 := hC.antisymm (tail_one_le omegaSingular)
    obtain ⟨k,hk⟩ := ordinaryWrhoTailMinimum_attained (lambdaOmega : Cardinal.{u}) omegaSingular.pos
    have hk' : Order.cof (OrdinaryWrhoTuple lambdaOmega k.val) = 1 := hk.trans hc
    obtain ⟨T,hT⟩ := (Order.cof_eq_one_iff (α := OrdinaryWrhoTuple lambdaOmega k.val)).mp hk'
    obtain ⟨n,hn⟩ := BlockIncidence.InternalSparse.PairedAligned.thresholds_cofinal k.val k.property
    refine ⟨n+1,fun m hm => ?_⟩
    let b : Cardinal.{u} := ℵ_ (m : Ordinal.{u})
    have hb : b < lambdaOmega := Cardinal.aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 _)
    have hkb : k.val ≤ b := hn.trans (Cardinal.aleph_le_aleph.mpr (by exact_mod_cast hm))
    have hp : b ∈ Set.range (Order.succ : Cardinal.{u} → Cardinal.{u}) := by
      cases m with
      | zero => omega
      | succ l =>
        refine ⟨ℵ_ (l : Ordinal.{u}),?_⟩
        simp [b,Nat.cast_succ]
    let j : SuccessorEntry (lambdaOmega : Cardinal.{u}) k.val :=
      ⟨DegreeCode.encode _ b hb,by simpa only [DegreeCode.value_encode] using And.intro hkb hp⟩
    have hj : entryScale j = b := DegreeCode.value_encode _ b hb
    have he : ordinaryHostNumber (entryScale j) = 1 := by
      apply (Order.cof_eq_one_iff (α := GraphCode (entryScale j))).mpr
      refine ⟨T j,fun X => ?_⟩
      let X' : OrdinaryWrhoTuple lambdaOmega k.val := Function.update T j X
      simpa [X'] using hT X' j
    change ordinaryHostNumber b = 1
    rwa [← hj]
  · rintro ⟨n,hn⟩
    let k : Set.Iio (lambdaOmega : Cardinal.{u}) :=
      ⟨ℵ_ (n : Ordinal.{u}),Cardinal.aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 _)⟩
    have hi (i : SuccessorEntry (lambdaOmega : Cardinal.{u}) k.val) :
        ordinaryHostNumber (entryScale i) = 1 := by
      have hInf : ℵ₀ ≤ entryScale i := by
        exact (show ℵ₀ ≤ k.val by
          change ℵ₀ ≤ ℵ_ (n : Ordinal.{u})
          rw [← Cardinal.aleph_zero]
          exact Cardinal.aleph.monotone zero_le).trans i.property.1
      obtain ⟨o,ho⟩ := Cardinal.mem_range_aleph_iff.mpr hInf
      have hlim : o < (Ordinal.omega0 : Ordinal.{u}) :=
        Cardinal.aleph_lt_aleph.mp (ho.trans_lt i.val.value_lt)
      obtain ⟨m,rfl⟩ := Ordinal.lt_omega0.mp hlim
      have hr : n ≤ m := by
        have hnm : ℵ_ (n : Ordinal.{u}) ≤ ℵ_ (m : Ordinal.{u}) := i.property.1.trans_eq ho.symm
        exact_mod_cast Cardinal.aleph_le_aleph.mp hnm
      exact ho ▸ hn m hr
    have common : Order.cof (OrdinaryWrhoTuple (lambdaOmega : Cardinal.{u}) k.val) = 1 := by
      let pick (i : SuccessorEntry (lambdaOmega : Cardinal.{u}) k.val) :=
        (Order.cof_eq_one_iff.mp (hi i)).choose
      exact Order.cof_eq_one_iff.mpr
        ⟨pick,fun X i => (Order.cof_eq_one_iff.mp (hi i)).choose_spec (X i)⟩
    exact (ciInf_le' (fun k : Set.Iio (lambdaOmega : Cardinal.{u}) =>
      Order.cof (OrdinaryWrhoTuple lambdaOmega k.val)) k).trans_eq common

/-- All host budgets in the first chapter theorem, hence the three least
host numbers, and the exact two one-host criteria. -/
theorem uni_val_A :
    (∀ q : Cardinal.{u}, ForestCover lambdaOmega q ↔ E ≤ q) ∧
    (∀ q : Cardinal.{u}, AllInternalCover lambdaOmega q ↔ max E C ≤ q) ∧
    (∀ q : Cardinal.{u}, BlockCover lambdaOmega q ↔ E ≤ q) ∧
    (ForestCover (lambdaOmega : Cardinal.{u}) 1 ↔ (2 : Cardinal.{u}) ^ ℵ₀ < lambdaOmega) ∧
    (AllInternalCover (lambdaOmega : Cardinal.{u}) 1 ↔
      (2 : Cardinal.{u}) ^ ℵ₀ < lambdaOmega ∧ EventualOrdinary.{u}) := by
  refine ⟨forest_E_exact,all_exact,countable_block_E_exact,
    (forest_E_exact 1).trans real_catalogue_one_iff,?_⟩
  rw [all_exact,max_le_iff,real_catalogue_one_iff,tail_one_iff]

#print axioms tail_one_iff
#print axioms uni_val_A

/-- Literal least-cardinal forms of the three equations and their two
one-host criteria. These numbers are attained by the budget statements,
not merely lower bounds on a possibly empty class of cover sizes. -/
theorem uni_val_A_numbers :
    let F := sInf {q : Cardinal.{u} | ForestCover lambdaOmega q}
    let V := sInf {q : Cardinal.{u} | AllInternalCover lambdaOmega q}
    let B := sInf {q : Cardinal.{u} | BlockCover lambdaOmega q}
    F = E ∧ V = max E C ∧ B = F ∧
      (F = 1 ↔ (2 : Cardinal.{u}) ^ ℵ₀ < lambdaOmega) ∧
      (V = 1 ↔ (2 : Cardinal.{u}) ^ ℵ₀ < lambdaOmega ∧ EventualOrdinary.{u}) := by
  dsimp only
  have hF : {q : Cardinal.{u} | ForestCover lambdaOmega q} = Set.Ici E :=
    Set.ext (fun q => forest_E_exact q)
  have hV : {q : Cardinal.{u} | AllInternalCover lambdaOmega q} = Set.Ici (max E C) :=
    Set.ext (fun q => all_exact q)
  have hB : {q : Cardinal.{u} | BlockCover lambdaOmega q} = Set.Ici E :=
    Set.ext (fun q => countable_block_E_exact q)
  rw [hF,hV,hB,csInf_Ici,csInf_Ici]
  have hE : (1 : Cardinal.{u}) ≤ E :=
    GlobalValency.globalPositive (wrhoRealCoverNumber_attained
      (((2 : Cardinal.{u}) ^ ℵ₀).ord.ToType) (κ := lambdaOmega) le_rfl)
  have hMax := hE.trans (le_max_left (E : Cardinal.{u}) (C : Cardinal.{u}))
  exact ⟨rfl,rfl,rfl,
    ⟨fun h => real_catalogue_one_iff.mp h.le,fun h =>
      (real_catalogue_one_iff.mpr h).antisymm hE⟩,
    ⟨fun h => uni_val_A.2.2.2.2.mp ((all_exact 1).mpr h.le),fun h =>
      ((all_exact 1).mp (uni_val_A.2.2.2.2.mpr h)).antisymm hMax⟩⟩

#print axioms uni_val_A_numbers

end
end IU.Root.MainSingularValency
