import IUCompactFibreDerivativePeel

open Set Function Filter MeasureTheory Ordinal Order Topology TopologicalSpace
open scoped Classical Topology
namespace InvariantsUniversality.CountableNovikov
open PrimeExtension PrimeChain

universe u v

/-- Actual descending analytic fibres of the Saint-Raymond derivative. -/
def fibreDerivativeStage {X : Type u} {W : Type v} (f : W→X×Cantor)
    (Q : Set (X×Cantor)) (V : ℕ→Set W) (a : Ordinal.{0}) : Set W :=
  Ordinal.limitRecOn (motive:=fun _=>Set W) a Set.univ
    (fun _=>fibreDerivative f Q V) (fun b _ Z=>⋂ c : Iio b,Z c.val c.property)

@[simp] theorem fibreDerivativeStage_zero {X : Type u} {W : Type v}
    (f : W→X×Cantor) (Q : Set (X×Cantor)) (V : ℕ→Set W) :
    fibreDerivativeStage f Q V 0=Set.univ := by simp [fibreDerivativeStage]

@[simp] theorem fibreDerivativeStage_add_one {X : Type u} {W : Type v}
    (f : W→X×Cantor) (Q : Set (X×Cantor)) (V : ℕ→Set W) (a : Ordinal.{0}) :
    fibreDerivativeStage f Q V (a+1)=fibreDerivative f Q V (fibreDerivativeStage f Q V a) := by
  simp [fibreDerivativeStage]

theorem fibreDerivativeStage_limit {X : Type u} {W : Type v}
    (f : W→X×Cantor) (Q : Set (X×Cantor)) (V : ℕ→Set W) {a : Ordinal.{0}}
    (h : IsSuccLimit a) :
    fibreDerivativeStage f Q V a=⋂ b : Iio a,fibreDerivativeStage f Q V b.val := by
  unfold fibreDerivativeStage
  rw [Ordinal.limitRecOn_limit _ _ _ _ h]

theorem fibreDerivativeStage_antitone {X : Type u} {W : Type v}
    (f : W→X×Cantor) (Q : Set (X×Cantor)) (V : ℕ→Set W) :
    Antitone (fibreDerivativeStage f Q V) := by
  intro a b
  induction b using Ordinal.limitRecOn with
  | zero =>
    intro le
    rw [le_antisymm le (zero_le : 0≤a)]
  | add_one b ih =>
    intro le
    rcases eq_or_lt_of_le le with rfl|lt
    · exact Subset.rfl
    · rw [fibreDerivativeStage_add_one]
      exact (inter_subset_left).trans (ih (lt_add_one_iff.mp lt))
  | limit b lim ih =>
    intro le
    rcases eq_or_lt_of_le le with rfl|lt
    · exact Subset.rfl
    · rw [fibreDerivativeStage_limit f Q V lim]
      exact iInter_subset _ (⟨a,lt⟩ : Iio b)

theorem fibreDerivativeStage_analytic {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {W : Type v} [TopologicalSpace W] [PolishSpace W] [MeasurableSpace W] [BorelSpace W]
    {f : W→X×Cantor} (cf : Continuous f) {Q : Set (X×Cantor)} (aQ : AnalyticSet Q)
    {V : ℕ→Set W} (oV : ∀ n,IsOpen (V n)) {a : Ordinal.{0}} (ha : a<ω₁) :
    AnalyticSet (fibreDerivativeStage f Q V a) := by
  induction a using Ordinal.limitRecOn with
  | zero => rw [fibreDerivativeStage_zero]; exact MeasurableSet.univ.analyticSet
  | add_one a ih =>
    rw [fibreDerivativeStage_add_one]
    exact fibreDerivative_analytic cf aQ oV (ih ((show a<a+1 by rw [← succ_eq_add_one]; exact Order.lt_succ a).trans ha))
  | limit a lim ih =>
    let : Countable (Iio a) := (Cardinal.countable_Iio_of_lt_omega_one ha).to_subtype
    let : Nonempty (Iio a) := ⟨⟨0,lim.bot_lt⟩⟩
    rw [fibreDerivativeStage_limit f Q V lim]
    exact AnalyticSet.iInter (fun b=>ih b.val b.property (b.property.trans ha))

/-- Membership in a genuine countable union of Borel compact fields,
not a uniformization or a predetermined finite compact cover. -/
def BorelCompactFibreCover {X : Type u} [MeasurableSpace X] (A Q : Set (X×Cantor)) : Prop :=
  ∃ D : ℕ→ClopenLayerField X,A⊆⋃ n,(D n).graph ∧ ∀ n,Disjoint Q (D n).graph

theorem BorelCompactFibreCover.empty {X : Type u} [MeasurableSpace X] (Q : Set (X×Cantor)) :
    BorelCompactFibreCover ∅ Q := by
  let D : ClopenLayerField X := ⟨fun _ _=>∅,fun _ _=>MeasurableSet.empty⟩
  refine ⟨fun _=>D,empty_subset _,fun _=>?_⟩
  have ep : D.graph=∅ := eq_empty_iff_forall_notMem.mpr (fun _ hx=>hx 0)
  rw [ep]
  exact disjoint_empty _

theorem BorelCompactFibreCover.mono {X : Type u} [MeasurableSpace X]
    {A B Q : Set (X×Cantor)} (h : BorelCompactFibreCover B Q) (sub : A⊆B) :
    BorelCompactFibreCover A Q := by
  obtain ⟨D,d,dis⟩ := h
  exact ⟨D,sub.trans d,dis⟩

theorem BorelCompactFibreCover.iUnion {X : Type u} [MeasurableSpace X]
    {A : ℕ→Set (X×Cantor)} {Q : Set (X×Cantor)}
    (h : ∀ n,BorelCompactFibreCover (A n) Q) : BorelCompactFibreCover (⋃ n,A n) Q := by
  choose D inc dis using h
  let P : ℕ≃ℕ×ℕ := Nat.pairEquiv.symm
  refine ⟨fun k=>D (P k).1 (P k).2,?_,fun k=>dis (P k).1 (P k).2⟩
  intro x hx
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp (inc n hn)
  apply mem_iUnion.mpr
  refine ⟨P.symm (n,j),?_⟩
  simpa only [P.apply_symm_apply] using hj

theorem BorelCompactFibreCover.union {X : Type u} [MeasurableSpace X]
    {A B Q : Set (X×Cantor)} (ha : BorelCompactFibreCover A Q)
    (hb : BorelCompactFibreCover B Q) : BorelCompactFibreCover (A∪B) Q := by
  let C (n : ℕ) := if n=0 then A else B
  apply (BorelCompactFibreCover.iUnion (A:=C) (Q:=Q) (by
    intro n
    by_cases hn : n=0
    · simpa only [C,ite_eq_left hn] using ha
    · simpa only [C,ite_eq_right hn] using hb)).mono
  intro x hx
  rcases hx with hx|hx
  · exact mem_iUnion.mpr ⟨0,by simpa [C] using hx⟩
  · exact mem_iUnion.mpr ⟨1,by simpa [C] using hx⟩

/-- Saint-Raymond Lemma 5: a Borel hull of any countable derivative
leaves a countably compact-covered complement. -/
theorem fibreDerivativeStage_peel {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {W : Type v} [TopologicalSpace W] [PolishSpace W] [MeasurableSpace W] [BorelSpace W]
    {f : W→X×Cantor} (cf : Continuous f) {Q : Set (X×Cantor)} (aQ : AnalyticSet Q)
    {V : ℕ→Set W} (oV : ∀ n,IsOpen (V n)) {a : Ordinal.{0}} (ha : a<ω₁)
    {B : Set W} (mB : MeasurableSet B) (cover : fibreDerivativeStage f Q V a⊆B) :
    BorelCompactFibreCover (f '' Bᶜ) Q := by
  revert B
  induction a using Ordinal.limitRecOn with
  | zero =>
    intro B _ cover
    rw [fibreDerivativeStage_zero] at cover
    rw [eq_univ_of_univ_subset cover,compl_univ,image_empty]
    exact BorelCompactFibreCover.empty Q
  | add_one a ih =>
    intro B mB cover
    have ha' : a<ω₁ := (show a<a+1 by rw [← succ_eq_add_one]; exact Order.lt_succ a).trans ha
    let Z := fibreDerivativeStage f Q V a
    have aZ : AnalyticSet Z := fibreDerivativeStage_analytic cf aQ oV ha'
    rw [fibreDerivativeStage_add_one] at cover
    obtain ⟨D,inc,dis⟩ := fibreDerivative_peel cf aQ oV aZ mB cover
    let G := ⋃ n,(D n).graph
    have mG : MeasurableSet G := MeasurableSet.iUnion (fun n=>(D n).graph_borel)
    have hZ : Z⊆B∪f ⁻¹' G := by
      intro z hz
      by_cases hb : z∈B
      · exact Or.inl hb
      · exact Or.inr (inc ⟨z,⟨hz,hb⟩,rfl⟩)
    have hs := ih ha' (mB.union (mG.preimage cf.measurable)) hZ
    apply (BorelCompactFibreCover.union (show BorelCompactFibreCover G Q from ⟨D,Subset.rfl,dis⟩) hs).mono
    rintro _ ⟨z,hz,rfl⟩
    by_cases ht : f z∈G
    · exact Or.inl ht
    · exact Or.inr ⟨z,fun h=>h.elim hz ht,rfl⟩
  | limit a lim ih =>
    intro B mB cover
    let : Countable (Iio a) := (Cardinal.countable_Iio_of_lt_omega_one ha).to_subtype
    let : Nonempty (Iio a) := ⟨⟨0,lim.bot_lt⟩⟩
    obtain ⟨d,sd⟩ := exists_surjective_nat (Iio a)
    let R (n : ℕ) := fibreDerivativeStage f Q V (d n).val \ B
    have aR (n : ℕ) : AnalyticSet (R n) :=
      analytic_binary_inter (fibreDerivativeStage_analytic cf aQ oV
        ((d n).property.trans ha)) mB.compl.analyticSet
    have noR : (⋂ n,R n)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have noB := (mem_iInter.mp hz 0).2
      apply noB
      apply cover
      rw [fibreDerivativeStage_limit f Q V lim]
      apply mem_iInter.mpr
      intro b
      obtain ⟨n,rfl⟩ := sd b
      exact (mem_iInter.mp hz n).1
    obtain ⟨U,mU,incU,noU⟩ := countable_analytic_novikov R aR noR
    let A (n : ℕ) := f '' (B∪U n)ᶜ
    have hA (n : ℕ) : BorelCompactFibreCover (A n) Q := by
      apply ih (d n).val (d n).property ((d n).property.trans ha) (mB.union (mU n))
      intro z hz
      by_cases hb : z∈B
      · exact Or.inl hb
      · exact Or.inr (incU n ⟨hz,hb⟩)
    apply (BorelCompactFibreCover.iUnion hA).mono
    rintro _ ⟨z,hz,rfl⟩
    have hn : ¬∀ n,z∈U n := by
      intro H
      have h := mem_iInter.mpr H
      rw [noU] at h
      exact h
    obtain ⟨n,hn⟩ := not_forall.mp hn
    exact mem_iUnion.mpr ⟨n,⟨z,fun h=>h.elim hz hn,rfl⟩⟩

/-- Saint-Raymond Corollary 6, with the genuine extinction premise explicit. -/
theorem compact_fibre_cover_of_derivative_extinct {X : Type u}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {W : Type v} [TopologicalSpace W] [PolishSpace W] [MeasurableSpace W] [BorelSpace W]
    {f : W→X×Cantor} (cf : Continuous f) {Q : Set (X×Cantor)} (aQ : AnalyticSet Q)
    {V : ℕ→Set W} (oV : ∀ n,IsOpen (V n)) {a : Ordinal.{0}} (ha : a<ω₁)
    (gone : fibreDerivativeStage f Q V a=∅) : BorelCompactFibreCover (range f) Q := by
  have h := fibreDerivativeStage_peel cf aQ oV ha MeasurableSet.empty gone.subset
  simpa only [compl_empty,image_univ] using h

end InvariantsUniversality.CountableNovikov
