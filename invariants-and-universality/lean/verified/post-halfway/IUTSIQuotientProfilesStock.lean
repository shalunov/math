import IUMarkedOrbitKechrisLouveauStock

namespace InvariantsUniversality.NonarchimedeanTSI
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open EPiToken (EPiDomain epi)
open MarkedFreeze (BorelRed)
open scoped Classical Topology
noncomputable section

universe u v w
variable {G : Type u} [Group G]
variable {X : Type v} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
variable {Q : Type w} [Group Q]

def quotientHitRead (φ : G→*Q) (U : ℕ→Set X) (x : X) (a : Q) : Cantor :=
  fun i=>if ∃ g : G,φ g=a ∧ g • x∈U i then true else false

def permuteReads (a : Q) (c : Q→Cantor) : Q→Cantor := fun b=>c (b*a)

omit [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem quotientHitRead_equivariant (φ : G→*Q) (U : ℕ→Set X) (x : X) (g : G) :
    quotientHitRead φ U (g • x)=permuteReads (φ g) (quotientHitRead φ U x) := by
  funext a i
  have hEq : (∃ b : G,φ b=a ∧ b • (g • x)∈U i) ↔
      ∃ b : G,φ b=a*φ g ∧ b • x∈U i := by
    constructor
    · rintro ⟨b,hb,hx⟩
      exact ⟨b*g,by rw [map_mul,hb],by simpa only [mul_smul] using hx⟩
    · rintro ⟨b,hb,hx⟩
      exact ⟨b*g⁻¹,by rw [map_mul,map_inv,hb,mul_inv_cancel_right],
        by simpa only [←mul_smul,inv_mul_cancel_right] using hx⟩
  simp only [quotientHitRead,permuteReads,hEq]

theorem quotientHitRead_measurable [ContinuousConstSMul G X] (φ : G→*Q) (U : ℕ→Set X)
    (hU : ∀ i,IsOpen (U i)) : Measurable (quotientHitRead φ U) := by
  apply measurable_pi_iff.mpr
  intro a
  apply measurable_pi_iff.mpr
  intro i
  have hO : IsOpen {x : X | ∃ g : G,φ g=a ∧ g • x ∈ U i} := by
    rw [show {x : X | ∃ g : G,φ g=a ∧ g • x∈U i} =
      ⋃ g : {g : G // φ g=a},(fun x : X=>g.val • x) ⁻¹' U i by
      ext x
      constructor
      · rintro ⟨g,hg,hx⟩
        exact mem_iUnion.mpr ⟨⟨g,hg⟩,hx⟩
      · intro hx
        obtain ⟨g,hg⟩ := mem_iUnion.mp hx
        exact ⟨g.val,g.property,hg⟩]
    exact isOpen_iUnion fun g=>(hU i).preimage (continuous_const_smul g.val)
  exact measurable_const.ite hO.measurableSet measurable_const

theorem measurable_permuteReads (a : Q) : Measurable (permuteReads a) :=
  measurable_pi_iff.mpr fun b=>measurable_pi_apply (b*a)

def LevelReadOrbit (Q : Type w) [Group Q] : Setoid (Q→Cantor) where
  r c d := ∃ a : Q,permuteReads a c=d
  iseqv := by
    constructor
    · intro c
      exact ⟨1,funext fun _=>by simp [permuteReads]⟩
    · rintro c d ⟨a,rfl⟩
      exact ⟨a⁻¹,funext fun _=>by simp [permuteReads]⟩
    · rintro c d f ⟨a,rfl⟩ ⟨b,rfl⟩
      exact ⟨b*a,funext fun _=>by simp [permuteReads,mul_assoc]⟩

theorem levelReadOrbit_borel [Countable Q] :
    MeasurableSet {p : (Q→Cantor)×(Q→Cantor) | LevelReadOrbit Q p.1 p.2} := by
  rw [show {p : (Q→Cantor)×(Q→Cantor) | LevelReadOrbit Q p.1 p.2} =
    ⋃ a : Q,{p | permuteReads a p.1=p.2} by
    ext p
    change (∃ a,permuteReads a p.1=p.2) ↔ _
    exact ⟨fun ⟨a,h⟩=>mem_iUnion.mpr ⟨a,h⟩,mem_iUnion.mp⟩]
  exact MeasurableSet.iUnion fun a=>measurableSet_eq_fun
    ((measurable_permuteReads a).comp measurable_fst) measurable_snd

theorem levelReadOrbit_countable (c : Q→Cantor) [Countable Q] :
    {d | LevelReadOrbit Q c d}.Countable :=
  (countable_range (f:=fun a : Q=>permuteReads a c)).mono fun _ h=>h

/-- Allison's full rank-one *record* comparison is a countable product of
countable Borel orbit relations, so the checked EΠ theorem applies without
an additional E∞ universality premise. Reflection of actual orbits is a
separate topological statement. -/
theorem quotientProfiles_to_epi {K : ℕ→Type w} [∀ n,Group (K n)] [∀ n,Countable (K n)]
    [ContinuousConstSMul G X] (φ : ∀ n,G→*K n) (U : ℕ→Set X) (hU : ∀ i,IsOpen (U i)) :
    BorelRed (fun x y : X=>∀ n,LevelReadOrbit (K n) (quotientHitRead (φ n) U x)
      (quotientHitRead (φ n) U y)) (epi (B:=Cantor)) := by
  obtain ⟨f,hf,hEq⟩ := MarkedRoster.countable_product_to_epi
    (fun n=>LevelReadOrbit (K n)) (fun _=>levelReadOrbit_borel) (fun _ x=>levelReadOrbit_countable x)
  exact ⟨fun x=>f (fun n=>quotientHitRead (φ n) U x),hf.comp
    (measurable_pi_iff.mpr fun n=>quotientHitRead_measurable (φ n) U hU),fun x y=>hEq _ _⟩

end
end InvariantsUniversality.NonarchimedeanTSI

#print axioms InvariantsUniversality.NonarchimedeanTSI.quotientProfiles_to_epi
