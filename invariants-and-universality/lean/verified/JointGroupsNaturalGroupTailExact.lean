module
public import JointGroupsNaturalBudgetsExact
public import JointGroupsSimultaneousExact
public import SingularValencyGlobalExact

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root IU.ValencyUpper IU.Root.GlobalValency IU.Root.DegreeThreshold IU.Root.OneCut
noncomputable section

instance derivedOrder {D : Type u} [Group D] {b : Cardinal.{u}} : Preorder (DerivedCode D b) where
  le G H := G.val.val.receives H.val.val
  le_refl G := by
    let : Group G.val.val.verts := G.val.val.group
    exact ⟨MonoidHom.id _,fun _ _ h => h⟩
  le_trans G H K := by
    let : Group G.val.val.verts := G.val.val.group
    let : Group H.val.val.verts := H.val.val.group
    let : Group K.val.val.verts := K.val.val.group
    rintro ⟨f,hf⟩ ⟨g,hg⟩
    exact ⟨g.comp f,hg.comp hf⟩

def trivialDerived (D : Type u) [Group D] (b : Cardinal.{u}) (hb : ℵ₀ ≤ b) : DerivedCode D b := by
  let X := PUnit.{u+1}
  have hX : Cardinal.mk X ≤ b := (Cardinal.mk_punit.trans_le (Cardinal.one_le_aleph0.trans hb))
  let G := normalGroup X hX
  have hc : ClassTwo X := fun a b c => Subsingleton.elim _ _
  exact ⟨⟨G,normalGroup_classTwo hX hc⟩,normalGroup_derivedFits hX 1 (fun _ _ _ => Subsingleton.elim _ _)⟩

abbrev GroupTail (D : Type u) [Group D] (m : ℕ) := ∀ i : ULift.{u} ℕ, DerivedCode D (tailScale m i)

abbrev groupBudget (D : Type u) [Group D] (m : ℕ) (q : Cardinal.{u}) :=
  groupCoverInternal emptyExceptions D (tailScale m) (tailScale m) q

theorem groupBudget_eq_cof (D : Type u) [Group D] (m : ℕ) (q : Cardinal.{u}) :
    groupBudget D m q ↔ Order.cof (GroupTail D m) ≤ q :=
  (emptyJoint_cover_iff _ q).trans (orderCof_le_iff_cofinalAt q).symm

theorem groupBudget_restrict {D : Type u} [Group D] {m n : ℕ} (hmn : m ≤ n) {q : Cardinal.{u}}
    (h : groupBudget D m q) : groupBudget D n q := by
  change groupCoverInternal emptyExceptions D (tailScale n) (tailScale n) q
  rw [show tailScale n = fun i => tailScale m (shiftNatural m n i) from funext (tailScale_shift hmn)]
  exact (emptyJoint_cover_iff _ q).mpr (product_cofinal_restrict
    (fun i (A B : DerivedCode D (tailScale m i)) => A ≤ B) (shiftNatural m n)
    (fun i => trivialDerived D (tailScale m i) (tailScale_infinite m i)) q
    ((emptyJoint_cover_iff _ q).mp h))

theorem groupBudget_seen_late {D : Type u} [AddCommGroup D] [DivisibleBy D ℤ] (hd : Cardinal.mk D ≤ 2 ^ ℵ₀)
    {p : ℕ} (hp : p.Prime) (e : Multiplicative (Pp p) →* Multiplicative D) (he : Function.Injective e) :
    ∃ m ≥ 1, ∀ n ≥ m, ∀ q, groupBudget (Multiplicative D) n q ↔
      graphBudget n q ∧ GlobalSubsetCover RealAlphabet Komega.{u} Komega.{u} q := by
  obtain ⟨m,hm,hE⟩ := late_real_budget RealAlphabet mk_real_alphabet
  refine ⟨m,hm,fun n hn q => ?_⟩
  have hpacks := (joint_groups_fixed_palette_equiv (I:=ULift.{u} ℕ) emptyExceptions hd hp.two_le e he
    (tailScale_infinite n) (tailScale_infinite n) (fun _ => le_rfl) (tailScale_power n) q).1
  have hB := (binary_graph_joint_equiv (I:=ULift.{u} ℕ) emptyExceptions
    (tailScale_infinite n) (tailScale_infinite n) q).trans (emptyJoint_cover_iff _ q)
  exact hpacks.trans (and_congr hB (hE n hn q))

theorem global_subset_budget_iff {X : Type u} (k q : Cardinal.{u}) :
    GlobalSubsetCover X k k q ↔ sInf {r | GlobalSubsetCover X k k r} ≤ q := by
  have hsome : ∃ r, GlobalSubsetCover X k k r := by
    refine ⟨Cardinal.mk (SmallSubset X k),Set.univ,Cardinal.mk_univ.le,?_⟩
    exact fun A => ⟨A,Set.mem_univ _,Set.Subset.rfl⟩
  let S := {r | GlobalSubsetCover X k k r}
  have hInf : sInf S ∈ S := csInf_mem hsome
  exact ⟨fun h => csInf_le (OrderBot.bddBelow S) h,fun h => cofinalAt_budget_mono h hInf⟩

theorem allInternalCover_at_omega (q : Cardinal.{u}) :
    AllInternalCover Komega.{u} q ↔
      max (ordinaryWrhoTailMinimum Komega.{u}) (ExceptionalMinimum Komega.{u} ℵ₀ Komega.{u}) ≤ q := by
  have hg : AllInternalCover Komega.{u} q ↔ WCover Komega.{u} Komega.{u} q :=
    ⟨cofinalAt_of_coding (fun (G : WGuest Komega.{u} Komega.{u}) => G.val) id
        (fun _ _ h => h) q,
      cofinalAt_of_coding (fun (G : CappedGraph Komega.{u}) =>
        (⟨G,(exceptional_le_low G.val.graph (τ:=ℵ₀) le_rfl).trans
          ((Cardinal.mk_subtype_le _).trans G.val.cardVertsLe)⟩ : WGuest Komega.{u} Komega.{u}))
        id (fun _ _ h => h) q⟩
  exact hg.trans (wrho_exact_all_budgets _ q le_rfl)

theorem joint_valency_group_budget {D : Type u} [AddCommGroup D] [DivisibleBy D ℤ] (hd : Cardinal.mk D ≤ 2 ^ ℵ₀)
    {p : ℕ} (hp : p.Prime) (e : Multiplicative (Pp p) →* Multiplicative D) (he : Function.Injective e)
    (q : Cardinal.{u}) :
    AllInternalCover Komega.{u} q ↔ (⨅ m : ℕ, Order.cof (GroupTail (Multiplicative D) m)) ≤ q := by
  obtain ⟨m,hm,hLate⟩ := groupBudget_seen_late hd hp e he
  have hE : GlobalSubsetCover RealAlphabet Komega.{u} Komega.{u} q ↔
      ExceptionalMinimum Komega.{u} ℵ₀ Komega.{u} ≤ q := by
    have heq : Nonempty (RealAlphabet ≃ (((2 : Cardinal.{u}) ^ ℵ₀).ord.ToType)) :=
      Cardinal.eq.mp (mk_real_alphabet.trans (Cardinal.mk_ord_toType _).symm)
    let e' := Classical.choice heq
    exact (show GlobalSubsetCover RealAlphabet Komega.{u} Komega.{u} q ↔
        GlobalSubsetCover (((2 : Cardinal.{u}) ^ ℵ₀).ord.ToType) Komega.{u} Komega.{u} q from
      ⟨equiv_global_cover e',equiv_global_cover e'.symm⟩).trans (global_subset_budget_iff _ _)
  have hsome : ((⨅ n : ℕ, Order.cof (GroupTail (Multiplicative D) n)) ≤ q) ↔
      ∃ n, groupBudget (Multiplicative D) n q := by
    refine ⟨fun hh => ?_,?_⟩
    · obtain ⟨n,hn⟩ := ciInf_mem (fun n : ℕ => Order.cof (GroupTail (Multiplicative D) n))
      exact ⟨n,(groupBudget_eq_cof _ _ _).mpr (hn.trans_le hh)⟩
    · rintro ⟨n,hn⟩
      exact (ciInf_le (OrderBot.bddBelow _) n).trans ((groupBudget_eq_cof _ _ _).mp hn)
  rw [allInternalCover_at_omega,hsome,max_le_iff]
  constructor
  · rintro ⟨hC,hR⟩
    obtain ⟨n,hn,hG⟩ := graphBudget_existsFromMin (m:=m) hC
    exact ⟨n,(hLate n ((le_max_right _ _).trans hn) q).mpr ⟨hG,hE.mpr hR⟩⟩
  · rintro ⟨n,hn⟩
    let k := max m n
    have hm' : m ≤ k := le_max_left _ _
    obtain ⟨hG,hR⟩ := (hLate k hm' q).mp (groupBudget_restrict (le_max_right _ _) hn)
    exact ⟨graphBudget_dominates_min (hm.trans hm') hG,hE.mp hR⟩

/-- One group order for both obstructions, 17.8.2 (`cmp:cor:joint-valency`). -/
theorem joint_valency_group_number {D : Type u} [AddCommGroup D] [DivisibleBy D ℤ] (hd : Cardinal.mk D ≤ 2 ^ ℵ₀)
    {p : ℕ} (hp : p.Prime) (e : Multiplicative (Pp p) →* Multiplicative D) (he : Function.Injective e) :
    sInf {q | AllInternalCover Komega.{u} q} = ⨅ m : ℕ, Order.cof (GroupTail (Multiplicative D) m) := by
  let q := ⨅ m : ℕ, Order.cof (GroupTail (Multiplicative D) m)
  have h : AllInternalCover Komega.{u} q := (joint_valency_group_budget hd hp e he q).mpr le_rfl
  let S := {q | AllInternalCover Komega.{u} q}
  exact le_antisymm (csInf_le (OrderBot.bddBelow S) (show q ∈ S from h))
    (le_csInf (show S.Nonempty from ⟨q,h⟩) (fun r hr => (joint_valency_group_budget hd hp e he r).mp hr))

#print axioms joint_valency_group_budget
#print axioms joint_valency_group_number
end
end IU.Root.Ch17.JointGroups
