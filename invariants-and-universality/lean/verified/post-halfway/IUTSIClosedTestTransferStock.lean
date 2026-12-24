import IUTSIQuotientProfilesStock

namespace InvariantsUniversality.NonarchimedeanTSI
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open scoped Classical Topology
noncomputable section

universe u v w
variable {G : Type u} [Group G] [TopologicalSpace G] [BaireSpace G]
variable {X : Type v} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

def cosetFiber {Q : Type w} [Group Q] (q : G→*Q) (a : Q) : Set G :=
  {g | q g=a}

def cosetOrbit {Q : Type w} [Group Q] (q : G→*Q) (a : Q) (x : X) : Set X :=
  (fun g : G=>g • x) '' cosetFiber q a

/-- A countable open-coset basis, satisfied by the actual open normal
subgroup quotients. No orbit separation is a hypothesis. -/
structure QuotientChartBasis (G : Type u) [Group G] [TopologicalSpace G] where
  K : ℕ→Type w
  groupK : ∀ n,Group (K n)
  q : ∀ n,G→*K n
  surj : ∀ n,Surjective (q n)
  openFiber : ∀ n a,IsOpen (cosetFiber (q n) a)
  basis : ∀ (V : Set G),IsOpen V→∀ g∈V,∃ n,cosetFiber (q n) (q n g) ⊆ V

attribute [instance] QuotientChartBasis.groupK

omit [BaireSpace G] [TopologicalSpace G] [ContinuousSMul G X] in
theorem closure_cosetOrbit_of_equal_profile {Q : Type w} [Group Q] (q : G→*Q)
    (U : ℕ→Set X) (hU : IsTopologicalBasis (range U)) {a b : Q} {x y : X}
    (h : quotientHitRead q U x a=quotientHitRead q U y b) :
    closure (cosetOrbit q a x)=closure (cosetOrbit q b y) := by
  have ht (i : ℕ) :
      (cosetOrbit q a x∩U i).Nonempty ↔ (cosetOrbit q b y∩U i).Nonempty := by
    let A (t : Q) (p : X) := ∃ g : G,q g=t ∧ g • p∈U i
    have hc (t : Q) (p : X) : (cosetOrbit q t p∩U i).Nonempty ↔ A t p := by
      constructor
      · rintro ⟨_,⟨g,hg,rfl⟩,hu⟩
        exact ⟨g,hg,hu⟩
      · rintro ⟨g,hg,hu⟩
        exact ⟨g • p,⟨g,hg,rfl⟩,hu⟩
    rw [hc,hc]
    have h' := congrFun h i
    change (if A a x then true else false) = (if A b y then true else false) at h'
    by_cases h₀ : A a x <;> by_cases h₁ : A b y <;> simp_all
  have aux (S T : Set X) (hST : ∀ i,(S∩U i).Nonempty→(T∩U i).Nonempty) :
      closure S⊆closure T := by
    intro z hz
    apply mem_closure_iff.mp hz |> fun h=>mem_closure_iff.mpr ?_
    intro V hV hzV
    obtain ⟨_,⟨i,rfl⟩,hi,hVU⟩ := hU.exists_subset_of_mem_open hzV hV
    have hh := h (U i) (hU.isOpen (mem_range_self i)) hi
    obtain ⟨a,ha,hUa⟩ := hST i (by simpa only [inter_comm] using hh)
    exact ⟨a,hVU hUa,ha⟩
  exact (aux _ _ fun i=>(ht i).mp).antisymm (aux _ _ fun i=>(ht i).mpr)

omit [BaireSpace G] [TopologicalSpace G] [TopologicalSpace X] [ContinuousSMul G X] in
theorem quotientLevelComparison_symm {Q : Type w} [Group Q] (q : G→*Q)
    (U : ℕ→Set X) {x y : X}
    (h : LevelReadOrbit Q (quotientHitRead q U x) (quotientHitRead q U y)) :
    LevelReadOrbit Q (quotientHitRead q U y) (quotientHitRead q U x) :=
  (LevelReadOrbit Q).iseqv.symm h

theorem closed_test_transfer (B : QuotientChartBasis.{u,w} G)
    (U : ℕ→Set X) (hU : IsTopologicalBasis (range U)) {x y : X}
    (h : ∀ n,LevelReadOrbit (B.K n) (quotientHitRead (B.q n) U x)
      (quotientHitRead (B.q n) U y))
    {C : Set X} (hC : IsClosed C) :
    (¬IsMeagre {g : G | g • x∈C}) ↔ (¬IsMeagre {g : G | g • y∈C}) := by
  have aux (x y : X) (h : ∀ n,LevelReadOrbit (B.K n) (quotientHitRead (B.q n) U x)
      (quotientHitRead (B.q n) U y)) (hx : ¬IsMeagre {g : G | g • x∈C}) :
      ¬IsMeagre {g : G | g • y∈C} := by
    let D : Set G := {g | g • x∈C}
    have hD : IsClosed D := hC.preimage (continuous_id.smul continuous_const)
    have hI : (interior D).Nonempty := by
      by_contra! he
      have hm : IsNowhereDense D := by
        rw [IsNowhereDense,hD.closure_eq]
        exact he
      exact hx hm.isMeagre
    obtain ⟨g,hg⟩ := hI
    obtain ⟨n,hn⟩ := B.basis (interior D) isOpen_interior g hg
    obtain ⟨a,ha⟩ := h n
    let b := B.q n g * a⁻¹
    have he := (congrFun ha b).symm
    change quotientHitRead (B.q n) U y b=quotientHitRead (B.q n) U x (b*a) at he
    rw [show b*a=B.q n g by simp [b]] at he
    have hClosure := closure_cosetOrbit_of_equal_profile (B.q n) U hU he
    have hsub : cosetOrbit (B.q n) (B.q n g) x⊆C := by
      rintro _ ⟨k,hk,rfl⟩
      exact (interior_subset : interior D⊆D) (hn hk)
    have hy : cosetFiber (B.q n) b ⊆ {g : G | g • y∈C} :=
      fun k hk=>closure_minimal hsub hC (hClosure ▸ subset_closure ⟨k,hk,rfl⟩)
    obtain ⟨k,hk⟩ := B.surj n b
    exact fun hm=>not_isMeagre_of_isOpen (B.openFiber n b) ⟨k,hk⟩ (hm.mono hy)
  exact ⟨aux x y h,aux y x (fun n=>quotientLevelComparison_symm _ _ (h n))⟩

def ClosedUnion {Y : Type*} [TopologicalSpace Y] (C : Set Y) : Prop :=
  ∃ F : ℕ→Set Y,(∀ n,IsClosed (F n)) ∧ C=⋃ n,F n

theorem fSigma_test_transfer (B : QuotientChartBasis.{u,w} G)
    (U : ℕ→Set X) (hU : IsTopologicalBasis (range U)) {x y : X}
    (h : ∀ n,LevelReadOrbit (B.K n) (quotientHitRead (B.q n) U x)
      (quotientHitRead (B.q n) U y))
    {C : Set X} (hC : ClosedUnion C) :
    (¬IsMeagre {g : G | g • x∈C}) ↔ (¬IsMeagre {g : G | g • y∈C}) := by
  obtain ⟨F,hF,hEq⟩ := hC
  rw [hEq]
  have he (x : X) : {g : G | g • x∈⋃ n,F n} = ⋃ n,{g : G | g • x∈F n} := by
    ext g
    constructor
    · intro h
      obtain ⟨n,hn⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨n,hn⟩
    · intro h
      obtain ⟨n,hn⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨n,hn⟩
  rw [he,he]
  have hi (x : X) :
      (¬IsMeagre (⋃ n,{g : G | g • x∈F n})) ↔ ∃ n,¬IsMeagre {g : G | g • x∈F n} := by
    constructor
    · intro hh
      by_contra! hn
      exact hh (isMeagre_iUnion hn)
    · rintro ⟨n,hn⟩ hm
      exact hn (hm.mono (subset_iUnion (fun i=>{g : G | g • x∈F i}) n))
  rw [hi,hi]
  exact exists_congr fun n=>closed_test_transfer B U hU h (hF n)

end
end InvariantsUniversality.NonarchimedeanTSI

#print axioms InvariantsUniversality.NonarchimedeanTSI.fSigma_test_transfer
