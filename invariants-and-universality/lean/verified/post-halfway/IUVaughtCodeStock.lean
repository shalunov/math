import IUTSICosetPi03TestsStock

namespace InvariantsUniversality.NonarchimedeanTSI
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
noncomputable section
universe u v w

inductive VaughtCode (X : Type v) [TopologicalSpace X] : Type v
  | basic (U : Set X) (hU : IsOpen U)
  | compl (c : VaughtCode X)
  | sum (f : ℕ→VaughtCode X)

namespace VaughtCode
variable {X : Type v} [TopologicalSpace X]

def read : VaughtCode X→Set X
  | .basic U _=>U
  | .compl c=>(read c)ᶜ
  | .sum f=>⋃ n,read (f n)

theorem read_measurable [MeasurableSpace X] [BorelSpace X] (c : VaughtCode X) :
    MeasurableSet c.read := by
  induction c with
  | basic _ hU=>exact hU.measurableSet
  | compl _ ih=>exact ih.compl
  | sum _ ih=>exact MeasurableSet.iUnion ih

theorem exists_of_borel [MeasurableSpace X] [BorelSpace X] {A : Set X} (hA : MeasurableSet A) :
    ∃ c : VaughtCode X,c.read=A := by
  induction A,hA using MeasurableSet.induction_on_open with
  | isOpen U hU=>exact ⟨.basic U hU,rfl⟩
  | compl _ _ ih =>
    obtain ⟨c,rfl⟩ := ih
    exact ⟨.compl c,rfl⟩
  | iUnion f _ _ ih =>
    choose c h using ih
    exact ⟨.sum c,by simp only [read,h]⟩

def child : VaughtCode X→ℕ→VaughtCode X
  | .basic U hU,_=>.basic U hU
  | .compl c,_=>c
  | .sum f,n=>f n

def follow : List ℕ→VaughtCode X→VaughtCode X
  | [],c=>c
  | n::w,c=>follow w (c.child n)

theorem follow_append (a b : List ℕ) (c : VaughtCode X) :
    follow (a++b) c = follow b (follow a c) := by
  induction a generalizing c with
  | nil=>rfl
  | cons n a ih=>exact ih _

def codeBank (roots : ℕ→VaughtCode X) : Set (VaughtCode X) :=
  ⋃ n,range (fun w : List ℕ=>follow w (roots n))

theorem codeBank_countable (roots : ℕ→VaughtCode X) : (codeBank roots).Countable :=
  countable_iUnion fun _=>countable_range _

theorem root_mem_codeBank (roots : ℕ→VaughtCode X) (n : ℕ) : roots n∈codeBank roots :=
  mem_iUnion.mpr ⟨n,⟨[],rfl⟩⟩

theorem child_mem_codeBank {roots : ℕ→VaughtCode X} {c : VaughtCode X}
    (h : c∈codeBank roots) (n : ℕ) : c.child n∈codeBank roots := by
  obtain ⟨i,⟨w,rfl⟩⟩ := mem_iUnion.mp h
  exact mem_iUnion.mpr ⟨i,⟨w++[n],by change follow (w++[n]) (roots i)=_; rw [follow_append]; rfl⟩⟩

end VaughtCode

variable {G : Type u} [Group G] [TopologicalSpace G] [PolishSpace G]
variable {X : Type v} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X]

def deltaOn (B : QuotientChartBasis.{u,w} G) (A : Set X) (a : FiberIndex B) : Set X :=
  {x | ¬IsMeagre ({g : G | g • x∈A}∩fiberAt B a)}

omit [PolishSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem deltaOn_open (B : QuotientChartBasis.{u,w} G) {A : Set X} (hA : IsOpen A)
    (a : FiberIndex B) : IsOpen (deltaOn B A a) := by
  have he : deltaOn B A a = ⋃ g : fiberAt B a,(fun x : X=>g.val • x) ⁻¹' A := by
    ext x
    constructor
    · intro hx
      obtain ⟨g,hg,hga⟩ := nonempty_of_not_isMeagre hx
      exact mem_iUnion.mpr ⟨⟨g,hga⟩,hg⟩
    · intro hx
      obtain ⟨g,hg⟩ := mem_iUnion.mp hx
      exact not_isMeagre_of_isOpen
        ((hA.preimage (continuous_id.smul continuous_const)).inter (B.openFiber a.1 a.2))
        ⟨g.val,hg,g.property⟩
  rw [he]
  exact isOpen_iUnion fun g=>hA.preimage (continuous_const.smul continuous_id)

omit [PolishSpace G] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [ContinuousSMul G X] [TopologicalSpace X] in
theorem deltaOn_iUnion (B : QuotientChartBasis.{u,w} G) (A : ℕ→Set X) (a : FiberIndex B) :
    deltaOn B (⋃ n,A n) a = ⋃ n,deltaOn B (A n) a := by
  ext x
  let S (n : ℕ) := {g : G | g • x ∈ A n}∩fiberAt B a
  have hS : {g : G | g • x∈⋃ n,A n}∩fiberAt B a = ⋃ n,S n := by
    change ((fun g : G=>g • x) ⁻¹' (⋃ n,A n))∩fiberAt B a = _
    rw [preimage_iUnion,iUnion_inter]
    rfl
  change ¬IsMeagre ({g : G | g • x∈⋃ n,A n}∩fiberAt B a) ↔ _
  rw [hS]
  constructor
  · intro h
    by_contra! hn
    exact h (isMeagre_iUnion fun n=>Classical.not_not.mp
      (fun hm=>hn (mem_iUnion.mpr ⟨n,hm⟩)))
  · intro h hh
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    exact hn (hh.mono (subset_iUnion S n))

variable [MeasurableSpace G] [BorelSpace G]

omit [PolishSpace X] in
theorem deltaOn_compl (B : QuotientChartBasis.{u,w} G) {A : Set X} (hA : MeasurableSet A)
    (a : FiberIndex B) (x : X) :
    x∈deltaOn B Aᶜ a ↔ ∃ b : FiberIndex B,fiberAt B b⊆fiberAt B a ∧ x∉deltaOn B A b := by
  let Q : Set G := {g | g • x∈A}
  let U := fiberAt B a
  have hQ : MeasurableSet Q := hA.preimage (continuous_id.smul continuous_const).measurable
  change ¬IsMeagre (Qᶜ∩U) ↔ ∃ b : FiberIndex B,fiberAt B b⊆U ∧ ¬¬IsMeagre (Q∩fiberAt B b)
  constructor
  · intro hn
    obtain ⟨O,hO,hEq⟩ := (hQ.compl.inter (B.openFiber a.1 a.2).measurableSet).residualEq_isOpen
    have hne : ((Qᶜ∩U)∩O).Nonempty := by
      by_contra he
      apply hn
      dsimp [IsMeagre]
      filter_upwards [eventuallyEqSet_iff.mp hEq] with y hy
      exact fun hd=>he ⟨y,hd,hy.mp hd⟩
    obtain ⟨g,hg⟩ := hne
    obtain ⟨n,hn⟩ := B.basis (O∩U) (hO.inter (B.openFiber a.1 a.2)) g ⟨hg.2,hg.1.2⟩
    let b : FiberIndex B := ⟨n,B.q n g⟩
    have hsub : fiberAt B b⊆O∩U := hn
    refine ⟨b,hsub.trans inter_subset_right,Classical.not_not.mpr ?_⟩
    dsimp [IsMeagre]
    filter_upwards [eventuallyEqSet_iff.mp hEq] with y hy
    exact fun hd=>(hy.mpr (hsub hd.2).1).1 hd.1
  · rintro ⟨b,hb,hQb⟩ hm
    obtain ⟨g,hg⟩ := B.surj b.1 b.2
    apply not_isMeagre_of_isOpen (B.openFiber b.1 b.2) ⟨g,hg⟩
    apply ((Classical.not_not.mp hQb).union hm).mono
    intro k hk
    by_cases h : k∈Q
    · exact Or.inl ⟨h,hk⟩
    · exact Or.inr ⟨h,hb hk⟩

variable [IsTopologicalGroup G]

def shiftIndex (B : QuotientChartBasis.{u,w} G) (a : FiberIndex B) (g : G) : FiberIndex B :=
  ⟨a.1,a.2 * B.q a.1 g⟩

omit [PolishSpace G] [MeasurableSpace G] [BorelSpace G] [PolishSpace X]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [ContinuousSMul G X] in
theorem deltaOn_shift (B : QuotientChartBasis.{u,w} G) (A : Set X) (a : FiberIndex B) (x : X) (s : G) :
    s • x∈deltaOn B A a ↔ x∈deltaOn B A (shiftIndex B a s) := by
  let h := Homeomorph.mulRight s
  have he : {g : G | g • (s • x)∈A}∩fiberAt B a =
    h ⁻¹' ({g : G | g • x∈A}∩fiberAt B (shiftIndex B a s)) := by
    ext g
    change (g • s • x∈A ∧ B.q a.1 g=a.2) ↔
      (g*s) • x∈A ∧ B.q a.1 (g*s)=a.2*B.q a.1 s
    rw [mul_smul,map_mul,mul_right_cancel_iff]
  change ¬IsMeagre ({g : G | g • (s • x)∈A}∩fiberAt B a) ↔
    ¬IsMeagre ({g : G | g • x∈A}∩fiberAt B (shiftIndex B a s))
  rw [he]
  apply not_congr
  constructor
  · intro hm
    have ht := hm.preimage_of_isOpenMap h.symm.continuous h.symm.isOpenMap
    change IsMeagre (h.symm ⁻¹' (h ⁻¹' _)) at ht
    simpa only [←preimage_comp,Homeomorph.self_comp_symm,preimage_id] using ht
  · exact fun hm=>hm.preimage_of_isOpenMap h.continuous h.isOpenMap

end
end InvariantsUniversality.NonarchimedeanTSI

#print axioms InvariantsUniversality.NonarchimedeanTSI.VaughtCode.exists_of_borel
#print axioms InvariantsUniversality.NonarchimedeanTSI.deltaOn_open
