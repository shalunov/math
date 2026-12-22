module

public import RootUniformNumber

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root
variable {I : Type u} {V : I → Type u}

/-- Disjoint graph pooling keeps every actual vertex star of each summand. -/
def sigmaGraph (G : ∀ i, SimpleGraph (V i)) : SimpleGraph (Σ i, V i) where
  Adj a b := ∃ e : a.1 = b.1, (G b.1).Adj (congrArg V e ▸ a.2) b.2
  symm.symm := by
    rintro ⟨a,v⟩ ⟨b,w⟩ ⟨h,hw⟩
    change a = b at h
    subst b
    exact ⟨rfl,hw.symm⟩
  loopless.irrefl := by
    rintro ⟨a,v⟩ ⟨_,h⟩
    exact h.ne rfl

def sigmaGraphIn (G : ∀ i, SimpleGraph (V i)) (i : I) : G i ↪g sigmaGraph G where
  toFun := Sigma.mk i
  inj' := by intro x y h; cases h; rfl
  map_rel_iff' := by
    intro x y
    change (∃ e : i = i, (G i).Adj (congrArg V e ▸ x) y) ↔ (G i).Adj x y
    exact ⟨fun ⟨_,h⟩ => h, fun h => ⟨rfl,h⟩⟩

noncomputable def sigmaStarEquiv (G : ∀ i, SimpleGraph (V i)) (i : I) (x : V i) :
    (G i).neighborSet x ≃ (sigmaGraph G).neighborSet (Sigma.mk i x) := by
  apply Equiv.ofBijective (fun y => ⟨Sigma.mk i y.1,(sigmaGraphIn G i).toHom.map_adj y.2⟩)
  constructor
  · intro a b h
    exact Subtype.ext ((sigmaGraphIn G i).injective (congrArg Subtype.val h))
  · rintro ⟨⟨j,y⟩,h⟩
    obtain ⟨hi,ha⟩ := h
    change i = j at hi
    subst j
    exact ⟨⟨y,ha⟩,rfl⟩

theorem sigmaGraphIn_star (G : ∀ i, SimpleGraph (V i)) (i : I) (x : V i) :
    FillsStar (G i) (sigmaGraph G) (sigmaGraphIn G i) x := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y,hy,rfl⟩
    exact (sigmaGraphIn G i).toHom.map_adj hy
  · intro y hy
    obtain ⟨z,hz⟩ := (sigmaStarEquiv G i x).surjective ⟨y,hy⟩
    exact ⟨z.1,z.2,congrArg Subtype.val hz⟩

theorem sigmaGraphIn_valency (G : ∀ i, SimpleGraph (V i)) (i : I) :
    PreservesValency (G i) (sigmaGraph G) (sigmaGraphIn G i) :=
  fun x => Cardinal.mk_congr (sigmaStarEquiv G i x)

theorem sigmaGraphIn_isometry (G : ∀ i, SimpleGraph (V i)) (i : I) :
    PreservesEDist (G i) (sigmaGraph G) (sigmaGraphIn G i) :=
  anchor_distance_criterion (sigmaGraphIn G i) ∅ (fun x _ => sigmaGraphIn_star G i x)
    (fun _ hx => False.elim hx)

abbrev CappedGraph (κ : Cardinal.{u}) :=
  {Y : GraphCode κ // ∀ y, valency Y.graph y < κ}

/-- The bool selects induced exact-valency (false) or additionally isometric (true). -/
def UnrootedValMode {κ : Cardinal.{u}} (M : Bool) (A Y : GraphCode κ) : Prop :=
  ∃ f : A.graph ↪g Y.graph, PreservesValency A.graph Y.graph f ∧
    (M = true → PreservesEDist A.graph Y.graph f)

def RootedValMode {κ : Cardinal.{u}} (M : Bool) (A Y : PointedCode κ) : Prop :=
  ∃ f : A.base.graph ↪g Y.base.graph, f A.root = Y.root ∧
    PreservesValency A.base.graph Y.base.graph f ∧
    (M = true → PreservesEDist A.base.graph Y.base.graph f)

theorem rawPoolCard {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (Y : I → CappedGraph κ)
    (hI : Cardinal.mk I ≤ κ) : Cardinal.mk (Σ i, (Y i).val.verts) ≤ κ := by
  rw [Cardinal.mk_sigma]
  calc
    _ ≤ Cardinal.sum (fun _ : I => κ) := Cardinal.sum_le_sum _ _ fun i => (Y i).val.cardVertsLe
    _ = Cardinal.mk I * κ := Cardinal.sum_const' _ _
    _ ≤ κ * κ := mul_le_mul' hI le_rfl
    _ = κ := Cardinal.mul_eq_self hκ

noncomputable def poolHost {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (Y : I → CappedGraph κ)
    (hI : Cardinal.mk I ≤ κ) : CappedGraph κ := by
  let G : ∀ i, SimpleGraph ((Y i).val.verts) := fun i => (Y i).val.graph
  let e := GraphCode.normalIso (sigmaGraph G) (rawPoolCard hκ Y hI)
  refine ⟨GraphCode.ofGraph (sigmaGraph G) (rawPoolCard hκ Y hI),?_⟩
  intro v
  rw [valency_iso e.symm]
  obtain ⟨i,y⟩ := e.symm v
  exact ((sigmaGraphIn_valency G i y).symm.trans_lt ((Y i).property y))

theorem intoPoolHost {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (Y : I → CappedGraph κ)
    (hI : Cardinal.mk I ≤ κ) (M : Bool) (i : I) :
    UnrootedValMode M (Y i).val (poolHost hκ Y hI).val := by
  let G : ∀ i, SimpleGraph ((Y i).val.verts) := fun i => (Y i).val.graph
  let e := GraphCode.normalIso (sigmaGraph G) (rawPoolCard hκ Y hI)
  refine ⟨e.toEmbedding.comp (sigmaGraphIn G i),?_,?_⟩
  · exact fun x => (sigmaGraphIn_valency G i x).trans (valency_iso e _)
  · intro _
    exact fun x y => (preservesEDist_of_iso e _ _).trans (sigmaGraphIn_isometry G i x y)

theorem unrootedValMode_trans {κ : Cardinal.{u}} {M : Bool} {A B C : GraphCode κ}
    (h₁ : UnrootedValMode M A B) (h₂ : UnrootedValMode M B C) :
    UnrootedValMode M A C := by
  obtain ⟨f,hf,hd⟩ := h₁
  obtain ⟨g,hg,he⟩ := h₂
  exact ⟨g.comp f, fun x => (hf x).trans (hg (f x)),
    fun ht x y => (he ht (f x) (f y)).trans (hd ht x y)⟩

/-- Host loss function in the printed statement, preserving every budget. -/
noncomputable def rootLoss (κ p : Cardinal.{u}) : Cardinal.{u} := by
  classical
  exact if p ≤ κ then 1 else p

theorem rootLoss_le_iff {κ p c : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    rootLoss κ p ≤ c ↔ 1 ≤ c ∧ p ≤ c * κ := by
  classical
  by_cases hp : p ≤ κ
  · rw [rootLoss,ite_eq_left hp]
    exact ⟨fun hc => ⟨hc,hp.trans (by
        calc κ = 1 * κ := (one_mul κ).symm
             _ ≤ c * κ := mul_le_mul' hc le_rfl)⟩,And.left⟩
  · rw [rootLoss,ite_eq_right hp]
    have hκ₁ : 1 ≤ κ := (by simp : (1 : Cardinal.{u}) ≤ ℵ₀).trans hκ
    constructor
    · intro hc
      exact ⟨hκ₁.trans ((le_of_not_ge hp).trans hc),hc.trans (by
        calc c = c * 1 := (mul_one c).symm
             _ ≤ c * κ := mul_le_mul' le_rfl hκ₁)⟩
    · rintro ⟨_,hc⟩
      have hn : ¬ c ≤ κ := by
        intro h
        exact hp (hc.trans ((mul_le_mul' h le_rfl).trans_eq (Cardinal.mul_eq_self hκ)))
      rwa [Cardinal.mul_eq_left (hκ.trans (le_of_not_ge hn)) (le_of_not_ge hn) (Cardinal.aleph0_pos.trans_le hκ).ne'] at hc

#print axioms sigmaGraphIn_isometry
#print axioms poolHost
#print axioms rootLoss_le_iff

end IU.Root
