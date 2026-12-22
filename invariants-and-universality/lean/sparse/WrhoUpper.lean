module
public import WrhoExceptionalMenus
public import InvariantsAndUniversality.Universality.RootValency.GraphCode

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper
open IU.Root
noncomputable section

abbrev OrdinaryWrhoTuple (κ k : Cardinal.{u}) :=
  ∀ j : SuccessorEntry κ k, GraphCode (entryScale j)

def ordinaryWrhoTailRestrict {κ k t : Cardinal.{u}} (h : k ≤ t)
    (X : OrdinaryWrhoTuple κ k) : OrdinaryWrhoTuple κ t :=
  fun j => X ⟨j.val,h.trans j.property.1,j.property.2⟩

def ordinaryWrhoTailExtend {κ k t : Cardinal.{u}}
    (X : OrdinaryWrhoTuple κ t) : OrdinaryWrhoTuple κ k := by
  classical
  exact fun j => if h : t ≤ entryScale j then X ⟨j.val,h,j.property.2⟩ else ⟨∅,⊥⟩

theorem ordinaryWrhoTail_cover_restrict {κ k t c : Cardinal.{u}} (h : k ≤ t)
    (hC : CofinalAt (fun (A B : OrdinaryWrhoTuple κ k) => A ≤ B) c) :
    CofinalAt (fun (A B : OrdinaryWrhoTuple κ t) => A ≤ B) c := by
  refine cofinalAt_of_coding (ordinaryWrhoTailExtend (k := k))
    (ordinaryWrhoTailRestrict h) ?_ c hC
  intro A B hab j
  let i : SuccessorEntry κ k := ⟨j.val,h.trans j.property.1,j.property.2⟩
  have hv := hab i
  have hj : t ≤ entryScale i := j.property.1
  have hh : ordinaryWrhoTailExtend A i = A j := by
    unfold ordinaryWrhoTailExtend
    exact dite_eq_left hj
  change A j ≤ B i
  exact hh ▸ hv

def ordinaryWrhoTailMinimum (κ : Cardinal.{u}) : Cardinal.{u} :=
  ⨅ k : Set.Iio κ, Order.cof (OrdinaryWrhoTuple κ k.val)

theorem ordinaryWrhoTailMinimum_attained (κ : Cardinal.{u}) (hκ : 0 < κ) :
    ∃ k : Set.Iio κ, Order.cof (OrdinaryWrhoTuple κ k.val) = ordinaryWrhoTailMinimum κ := by
  let _ : Nonempty (Set.Iio κ) := ⟨⟨0,hκ⟩⟩
  exact ciInf_mem (fun k : Set.Iio κ => Order.cof (OrdinaryWrhoTuple κ k.val))

def paddedWrhoOrdinaryEmbedding {b : Cardinal.{u}} (X : GraphCode b) :
    X.verts ↪ b.ord.ToType :=
  Classical.choice ((Cardinal.le_def _ _).mp
    (((Cardinal.mk_subtype_le X.verts).trans_eq (Cardinal.mk_out b)).trans_eq
      (Cardinal.mk_ord_toType b).symm))

def paddedWrhoOrdinaryGraph {κ k : Cardinal.{u}} (X : OrdinaryWrhoTuple κ k)
    (j : SuccessorEntry κ k) : SimpleGraph (entryScale j).ord.ToType :=
  (X j).graph.map (paddedWrhoOrdinaryEmbedding (X j))

theorem wrho_tuple_host_budget
    (α : Ordinal.{u}) (k p ρ q : Cardinal.{u}) (hκ : (ℵ_ α).IsSingular)
    (hθ : ℵ₀ + α.card ≤ ℵ₀) (hθk : ℵ₀ < k) (hk : k < ℵ_ α) (hkp : k = Order.succ p)
    (hSup : (⨆ j : ULift.{u} ℕ, ladderCard ℵ₀ j.down) = ℵ_ α)
    (hLate : (2 : Cardinal.{u}) ^ ℵ₀ < ℵ_ α → (2 : Cardinal.{u}) ^ ℵ₀ ≤ k)
    (Z : Type u) (hZ : Cardinal.mk Z = (2 : Cardinal.{u}) ^ ℵ₀)
    (hρ : ρ ≤ ℵ_ α) (hGlobal : GlobalSubsetCover Z ρ (ℵ_ α) q)
    (U : ∀ j : SuccessorEntry (ℵ_ α) k, SimpleGraph (entryScale j).ord.ToType) :
    ∃ E : CountedCappedFamily (ℵ_ α) q,
      ∀ (V : Type u) (G : SimpleGraph V) (hV : Cardinal.mk V ≤ ℵ_ α)
        (_hd : ∀ x, valency G x < ℵ_ α)
        (_coord : ∀ i, G.induce (filteredLevel (graphEnumeration G (ℵ_ α) hV) (entryScale i)) ↪g U i)
        (_hExcept : Cardinal.mk (UpperWrhoExceptional G) ≤ ρ), E.Covers G := by
  rcases (ne_iff_lt_or_gt.mp (two_power_ne_finite_successor_sup ℵ₀ (ℵ_ α) le_rfl hSup)) with hs | hl
  · have hPow (j : SuccessorEntry (ℵ_ α) k) : (entryScale j) ^ ℵ₀ = entryScale j := by
      obtain ⟨n,hn⟩ := ladderCard_surj_interval ℵ₀ (ℵ_ α) (entryScale j) hSup
        (hθk.le.trans j.property.1) j.val.value_lt
      rw [← hn]
      change (Order.succ^[n] ℵ₀) ^ ℵ₀ = Order.succ^[n] ℵ₀
      rw [finite_successor_power_eq_max ℵ₀ le_rfl n]
      apply max_eq_left
      change (2 : Cardinal.{u}) ^ ℵ₀ ≤ ladderCard ℵ₀ n
      rw [hn]
      exact (hLate hs).trans j.property.1
    have hBudget : IndependentMenuCover
        (fun j : SuccessorEntry (ℵ_ α) k => ((entryScale j) ^ ℵ₀).ord.ToType) entryScale 1 := by
      let A : IndependentMenu (fun j : SuccessorEntry (ℵ_ α) k =>
          ((entryScale j) ^ ℵ₀).ord.ToType) entryScale :=
        fun j => ⟨Set.univ,Cardinal.mk_univ.trans_le
          ((Cardinal.mk_ord_toType _).trans_le (hPow j).le)⟩
      exact ⟨{A},(Cardinal.mk_singleton _).le,fun s => ⟨A,Set.mem_singleton _,fun _ => Set.subset_univ _⟩⟩
    have hOne : 1 ≤ q := by
      obtain ⟨F,hF,hC⟩ := hGlobal
      obtain ⟨z,hz,_⟩ := hC ⟨∅,by simp⟩
      exact (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨⟨z,hz⟩⟩)).trans hF
    obtain ⟨E,hE⟩ := fixed_ordinary_tuple_exact_small_power_upper α ℵ₀ k p 1 hκ
      hθ hθk hk hkp (fun j => (hPow j).trans_lt j.val.value_lt) hBudget U
    exact ⟨E.widen hOne,fun V G hV hd coord _ => hE V G hV hd coord⟩
  · exact fixed_ordinary_tuple_wrho_large_upper α k p ρ q hκ hθ hθk hk hkp hSup hl Z hZ hρ hGlobal U

def wrhoFusedFamilies {κ c q : Cardinal.{u}} {I : Type u}
    (hI : Cardinal.mk I ≤ c) (F : I → CountedCappedFamily κ q) :
    CountedCappedFamily κ (c*q) where
  Index := Σ i, (F i).Index
  count := by
    rw [Cardinal.mk_sigma]
    calc
      _ ≤ Cardinal.sum (fun _ : I => q) := Cardinal.sum_le_sum _ _ fun i => (F i).count
      _ = Cardinal.mk I * q := Cardinal.sum_const' _ _
      _ ≤ c*q := mul_le_mul' hI le_rfl
  Carrier := fun b => (F b.1).Carrier b.2
  graph := fun b => (F b.1).graph b.2
  size := fun b => (F b.1).size b.2
  degree := fun b => (F b.1).degree b.2

theorem wrhoFusedFamilies_covers {κ c q : Cardinal.{u}} {I V : Type u} {G : SimpleGraph V}
    (hI : Cardinal.mk I ≤ c) (F : I → CountedCappedFamily κ q) (i : I) :
    (F i).Covers G → (wrhoFusedFamilies hI F).Covers G := by
  rintro ⟨j,e,he⟩
  exact ⟨⟨i,j⟩,e,he⟩

theorem wrho_upper_from_tail_budgets
    (α : Ordinal.{u}) (k₀ ρ q c : Cardinal.{u}) (hκ : (ℵ_ α).IsSingular)
    (hθ : ℵ₀ + α.card ≤ ℵ₀) (hk₀ : k₀ < ℵ_ α)
    (hSup : (⨆ j : ULift.{u} ℕ, ladderCard ℵ₀ j.down) = ℵ_ α)
    (Z : Type u) (hZ : Cardinal.mk Z = (2 : Cardinal.{u}) ^ ℵ₀)
    (hρ : ρ ≤ ℵ_ α) (hGlobal : GlobalSubsetCover Z ρ (ℵ_ α) q)
    (hC : CofinalAt (fun (A B : OrdinaryWrhoTuple (ℵ_ α) k₀) => A ≤ B) c) :
    ∃ E : CountedCappedFamily (ℵ_ α) (c*q),
      ∀ (V : Type u) (G : SimpleGraph V), Cardinal.mk V ≤ ℵ_ α →
        (∀ x, valency G x < ℵ_ α) →
        Cardinal.mk (UpperWrhoExceptional G) ≤ ρ → E.Covers G := by
  let K := (2 : Cardinal.{u}) ^ ℵ₀
  let p := max k₀ (if K < ℵ_ α then K else ℵ₀)
  have hω : ℵ₀ < ℵ_ α := hκ.aleph0_le.lt_of_ne
    (fun h => Cardinal.not_isSingular_aleph0 (h.symm ▸ hκ))
  have hpl : p < ℵ_ α := by
    apply max_lt hk₀
    split <;> assumption
  let k := Order.succ p
  have hk₀k : k₀ ≤ k := (le_max_left _ _).trans (Order.le_succ p)
  have hpk : k < ℵ_ α := hκ.isSuccLimit.succ_lt hpl
  have hθk : ℵ₀ < k := by
    apply lt_of_le_of_lt _ (Order.lt_succ p)
    apply (le_max_right _ _).trans'
    split
    · exact (Cardinal.cantor ℵ₀).le
    · exact le_rfl
  have hLate : K < ℵ_ α → K ≤ k := by
    intro h
    exact ((by simp [h] : K ≤ if K < ℵ_ α then K else ℵ₀).trans (le_max_right _ _)).trans
      (Order.le_succ p)
  obtain ⟨T,hT,hCov⟩ := ordinaryWrhoTail_cover_restrict hk₀k hC
  have perTuple (a : T) :
      ∃ E : CountedCappedFamily (ℵ_ α) q,
        ∀ (V : Type u) (G : SimpleGraph V) (hV : Cardinal.mk V ≤ ℵ_ α)
          (_hd : ∀ x, valency G x < ℵ_ α)
          (_coord : ∀ j, G.induce (filteredLevel (graphEnumeration G (ℵ_ α) hV) (entryScale j))
            ↪g paddedWrhoOrdinaryGraph a.val j)
          (_hExcept : Cardinal.mk (UpperWrhoExceptional G) ≤ ρ), E.Covers G :=
    wrho_tuple_host_budget α k p ρ q hκ hθ hθk hpk rfl hSup hLate Z hZ hρ hGlobal
      (paddedWrhoOrdinaryGraph a.val)
  let F (a : T) := (perTuple a).choose
  refine ⟨wrhoFusedFamilies hT F,fun V G hV hd he => ?_⟩
  let E := graphEnumeration G (ℵ_ α) hV
  let sz (j : SuccessorEntry (ℵ_ α) k) :
      Cardinal.mk (filteredLevel E (entryScale j)) ≤ entryScale j :=
    mk_filteredLevel_le E (hθk.le.trans j.property.1)
  let X : OrdinaryWrhoTuple (ℵ_ α) k :=
    fun j => GraphCode.ofGraph (G.induce (filteredLevel E (entryScale j))) (sz j)
  obtain ⟨a,ha,hXA⟩ := hCov X
  let a' : T := ⟨a,ha⟩
  have hCoord (j : SuccessorEntry (ℵ_ α) k) :
      G.induce (filteredLevel E (entryScale j)) ↪g paddedWrhoOrdinaryGraph a j :=
    (SimpleGraph.Embedding.map (paddedWrhoOrdinaryEmbedding (a j)) (a j).graph).comp
      ((Classical.choice (hXA j)).comp (GraphCode.normalIso _ (sz j)).toEmbedding)
  exact wrhoFusedFamilies_covers hT F a' ((perTuple a').choose_spec V G hV hd hCoord he)

#print axioms wrho_tuple_host_budget
#print axioms wrho_upper_from_tail_budgets

section Pooling
variable {J : Type u} {X : J → Type u}

def wrhoPoolSigma (G : ∀ j, SimpleGraph (X j)) : SimpleGraph (Σ j, X j) where
  Adj a b := ∃ h : a.1 = b.1, (G b.1).Adj (congrArg X h ▸ a.2) b.2
  symm.symm := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨h,hy⟩
    change i = j at h
    subst j
    exact ⟨rfl,hy.symm⟩
  loopless.irrefl := by
    rintro ⟨i,x⟩ ⟨_,hx⟩
    exact hx.ne rfl

def wrhoPoolIn (G : ∀ j, SimpleGraph (X j)) (i : J) : G i ↪g wrhoPoolSigma G where
  toFun := Sigma.mk i
  inj' := by intro x y h; cases h; rfl
  map_rel_iff' := by
    intro x y
    change (∃ e : i = i, (G i).Adj (congrArg X e ▸ x) y) ↔ (G i).Adj x y
    exact ⟨fun ⟨_,h⟩ => h, fun h => ⟨rfl,h⟩⟩

theorem wrhoPoolIn_valency (G : ∀ j, SimpleGraph (X j)) (i : J) :
    PreservesValency (G i) (wrhoPoolSigma G) (wrhoPoolIn G i) := by
  intro x
  apply Cardinal.mk_congr
  apply Equiv.ofBijective (fun y : (G i).neighborSet x =>
    (⟨Sigma.mk i y.1,(wrhoPoolIn G i).toHom.map_adj y.2⟩ :
      (wrhoPoolSigma G).neighborSet (Sigma.mk i x)))
  constructor
  · intro a b h
    exact Subtype.ext ((wrhoPoolIn G i).injective (congrArg Subtype.val h))
  · rintro ⟨⟨j,y⟩,h⟩
    obtain ⟨hi,ha⟩ := h
    change i = j at hi
    subst j
    exact ⟨⟨y,ha⟩,rfl⟩

end Pooling

def wrhoPoolAtOne {κ q : Cardinal.{u}} (hω : ℵ₀ ≤ κ)
    (E : CountedCappedFamily κ q) (hE : Cardinal.mk E.Index ≤ κ) :
    CountedCappedFamily κ 1 where
  Index := ULift.{u} Unit
  count := by simp
  Carrier := fun _ => Σ j, E.Carrier j
  graph := fun _ => wrhoPoolSigma E.graph
  size := by
    intro _
    rw [Cardinal.mk_sigma]
    calc
      _ ≤ Cardinal.sum (fun _ : E.Index => κ) := Cardinal.sum_le_sum _ _ E.size
      _ = Cardinal.mk E.Index * κ := Cardinal.sum_const' _ _
      _ ≤ κ*κ := mul_le_mul' hE le_rfl
      _ = κ := Cardinal.mul_eq_self hω
  degree := fun _ ⟨i,x⟩ => ((wrhoPoolIn_valency E.graph i x).symm.trans_lt (E.degree i x))

theorem wrhoPoolAtOne_covers {κ q : Cardinal.{u}} {V : Type u} {G : SimpleGraph V} (hω : ℵ₀ ≤ κ)
    (E : CountedCappedFamily κ q) (hE : Cardinal.mk E.Index ≤ κ) :
    E.Covers G → (wrhoPoolAtOne hω E hE).Covers G := by
  rintro ⟨i,e,he⟩
  exact ⟨⟨()⟩,(wrhoPoolIn E.graph i).comp e,
    fun x => (he x).trans (wrhoPoolIn_valency E.graph i (e x))⟩

theorem wrho_upper_max_from_tail_budgets
    (α : Ordinal.{u}) (k₀ ρ q c : Cardinal.{u}) (hκ : (ℵ_ α).IsSingular)
    (hθ : ℵ₀ + α.card ≤ ℵ₀) (hk₀ : k₀ < ℵ_ α)
    (hSup : (⨆ j : ULift.{u} ℕ, ladderCard ℵ₀ j.down) = ℵ_ α)
    (Z : Type u) (hZ : Cardinal.mk Z = (2 : Cardinal.{u}) ^ ℵ₀)
    (hρ : ρ ≤ ℵ_ α) (hGlobal : GlobalSubsetCover Z ρ (ℵ_ α) q)
    (hC : CofinalAt (fun (A B : OrdinaryWrhoTuple (ℵ_ α) k₀) => A ≤ B) c) :
    ∃ E : CountedCappedFamily (ℵ_ α) (max c q),
      ∀ (V : Type u) (G : SimpleGraph V), Cardinal.mk V ≤ ℵ_ α →
        (∀ x, valency G x < ℵ_ α) →
        Cardinal.mk (UpperWrhoExceptional G) ≤ ρ → E.Covers G := by
  obtain ⟨E,hE⟩ := wrho_upper_from_tail_budgets α k₀ ρ q c hκ hθ hk₀ hSup Z hZ hρ hGlobal hC
  by_cases hi : ℵ₀ ≤ max c q
  · have hP := (mul_le_mul' (le_max_left c q) (le_max_right c q)).trans_eq (Cardinal.mul_eq_self hi)
    exact ⟨E.widen hP,hE⟩
  · have hz : Cardinal.mk E.Index ≤ ℵ_ α := E.count.trans
      ((mul_le_mul' ((le_max_left c q).trans ((le_of_not_ge hi).trans hκ.aleph0_le))
        ((le_max_right c q).trans ((le_of_not_ge hi).trans hκ.aleph0_le))).trans_eq
          (Cardinal.mul_eq_self hκ.aleph0_le))
    have hOne : 1 ≤ q := by
      obtain ⟨F,hF,hCov⟩ := hGlobal
      obtain ⟨z,hz,_⟩ := hCov ⟨∅,by simp⟩
      exact (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨⟨z,hz⟩⟩)).trans hF
    exact ⟨(wrhoPoolAtOne hκ.aleph0_le E hz).widen (hOne.trans (le_max_right c q)),
      fun V G hV hd he => wrhoPoolAtOne_covers hκ.aleph0_le E hz (hE V G hV hd he)⟩

theorem wrho_ladder_at_omega :
    (⨆ j : ULift.{u} ℕ, ladderCard (ℵ₀ : Cardinal.{u}) j.down) = ℵ_ (Ordinal.omega0 : Ordinal.{u}) := by
  have hN (n : ℕ) : ladderCard (ℵ₀ : Cardinal.{u}) n = ℵ_ (n : Ordinal.{u}) := by
    induction n with
    | zero => simp [ladderCard]
    | succ n ih =>
      rw [ladderCard,Function.iterate_succ_apply',← ladderCard,ih,
        Cardinal.succ_aleph,Nat.cast_succ]
  let f (j : ULift.{u} ℕ) : Cardinal.{u} := ℵ_ (j.down : Ordinal.{u})
  have hEq : (⨆ j : ULift.{u} ℕ, ladderCard (ℵ₀ : Cardinal.{u}) j.down) = ⨆ j, f j :=
    congrArg (fun g : ULift.{u} ℕ → Cardinal.{u} => ⨆ j, g j) (funext fun j => hN j.down)
  rw [hEq]
  apply le_antisymm
  · apply ciSup_le'
    intro j
    exact (Cardinal.aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 j.down : (j.down : Ordinal.{u}) < Ordinal.omega0)).le
  · have hInf : (ℵ_ (Ordinal.omega0 : Ordinal.{u})) =
          ⨆ a : Set.Iio (Ordinal.omega0 : Ordinal.{u}), ℵ_ a.val :=
      Cardinal.aleph_limit Ordinal.isSuccLimit_omega0
    rw [hInf]
    apply ciSup_le'
    intro j
    obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp j.property
    rw [hn]
    exact le_ciSup (f := f) Cardinal.bddAbove_of_small (ULift.up n)

theorem wrho_aleph_omega_upper (ρ q : Cardinal.{u}) (Z : Type u)
    (hZ : Cardinal.mk Z = (2 : Cardinal.{u}) ^ ℵ₀) (hρ : ρ ≤ ℵ_ (Ordinal.omega0 : Ordinal.{u}))
    (hGlobal : GlobalSubsetCover Z ρ (ℵ_ (Ordinal.omega0 : Ordinal.{u})) q) :
    ∃ E : CountedCappedFamily (ℵ_ (Ordinal.omega0 : Ordinal.{u}))
        (max (ordinaryWrhoTailMinimum (ℵ_ (Ordinal.omega0 : Ordinal.{u}))) q),
      ∀ (V : Type u) (G : SimpleGraph V), Cardinal.mk V ≤ ℵ_ (Ordinal.omega0 : Ordinal.{u}) →
        (∀ x, valency G x < ℵ_ (Ordinal.omega0 : Ordinal.{u})) →
        Cardinal.mk (UpperWrhoExceptional G) ≤ ρ → E.Covers G := by
  let α : Ordinal.{u} := Ordinal.omega0
  have hκ : (ℵ_ α).IsSingular := Cardinal.isSingular_aleph_omega0
  obtain ⟨k,hk⟩ := ordinaryWrhoTailMinimum_attained (ℵ_ α) hκ.pos
  have hC := (orderCof_le_iff_cofinalAt (X := OrdinaryWrhoTuple (ℵ_ α) k.val)
    (ordinaryWrhoTailMinimum (ℵ_ α))).mp hk.le
  exact wrho_upper_max_from_tail_budgets α k.val ρ q _ hκ (by simp [α,Ordinal.card_omega0])
    k.property wrho_ladder_at_omega Z hZ hρ hGlobal hC

#print axioms wrho_aleph_omega_upper

def wrhoRealCoverNumber (Z : Type u) (ρ κ : Cardinal.{u}) : Cardinal.{u} :=
  sInf {q | GlobalSubsetCover Z ρ κ q}

theorem wrhoRealCoverNumber_attained (Z : Type u) {ρ κ : Cardinal.{u}} (hρ : ρ ≤ κ) :
    GlobalSubsetCover Z ρ κ (wrhoRealCoverNumber Z ρ κ) := by
  have H : ({q : Cardinal.{u} | GlobalSubsetCover Z ρ κ q} : Set Cardinal.{u}).Nonempty := by
    let lift (s : SmallSubset Z ρ) : SmallSubset Z κ := ⟨s.val,s.property.trans hρ⟩
    exact ⟨Cardinal.mk (SmallSubset Z ρ),⟨Set.range lift,Cardinal.mk_range_le,
      fun s => ⟨lift s,⟨s,rfl⟩,Set.Subset.rfl⟩⟩⟩
  exact csInf_mem H

abbrev WrhoCappedCode (κ : Cardinal.{u}) :=
  { H : GraphCode κ // ∀ x, valency H.graph x < κ }

abbrev WrhoGuestCode (κ ρ : Cardinal.{u}) :=
  { G : GraphCode κ // (∀ x, valency G.graph x < κ) ∧
    Cardinal.mk (UpperWrhoExceptional G.graph) ≤ ρ }

theorem wrho_aleph_omega_internal_cover (ρ : Cardinal.{u}) (Z : Type u)
    (hZ : Cardinal.mk Z = (2 : Cardinal.{u}) ^ ℵ₀) (hρ : ρ ≤ ℵ_ (Ordinal.omega0 : Ordinal.{u})) :
    CofinalAt
      (fun (G : WrhoGuestCode (ℵ_ (Ordinal.omega0 : Ordinal.{u})) ρ)
        (H : WrhoCappedCode (ℵ_ (Ordinal.omega0 : Ordinal.{u}))) =>
        ∃ f : G.val.graph ↪g H.val.graph, PreservesValency G.val.graph H.val.graph f)
      (max (ordinaryWrhoTailMinimum (ℵ_ (Ordinal.omega0 : Ordinal.{u})))
        (wrhoRealCoverNumber Z ρ (ℵ_ (Ordinal.omega0 : Ordinal.{u})))) := by
  let κ : Cardinal.{u} := ℵ_ (Ordinal.omega0 : Ordinal.{u})
  obtain ⟨E,hE⟩ := wrho_aleph_omega_upper ρ (wrhoRealCoverNumber Z ρ κ)
    Z hZ hρ (wrhoRealCoverNumber_attained Z hρ)
  let host (i : E.Index) : WrhoCappedCode κ := by
    let H := GraphCode.ofGraph (E.graph i) (E.size i)
    let iso := GraphCode.normalIso (E.graph i) (E.size i)
    exact ⟨H,fun x => (valency_iso iso.symm x).trans_lt (E.degree i (iso.symm x))⟩
  refine ⟨Set.range host,Cardinal.mk_range_le.trans E.count,fun G => ?_⟩
  have hV : Cardinal.mk G.val.verts ≤ κ :=
    (Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_out κ)
  obtain ⟨i,f,hf⟩ := hE G.val.verts G.val.graph hV G.property.1 G.property.2
  let iso := GraphCode.normalIso (E.graph i) (E.size i)
  refine ⟨host i,⟨i,rfl⟩,?_⟩
  exact ⟨iso.toEmbedding.comp f,fun x => (hf x).trans (valency_iso iso (f x))⟩

#print axioms wrhoRealCoverNumber_attained
#print axioms wrho_aleph_omega_internal_cover


end
end IU.ValencyUpper
