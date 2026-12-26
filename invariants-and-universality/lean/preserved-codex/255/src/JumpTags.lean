import JumpData

open Set Filter Function TopologicalSpace MeasureTheory
open scoped Topology
open InvariantsUniversality.LeastSupports.IdealField

namespace InvariantsUniversality.LeastSupports.IdealJumpPortable

variable {L : Type} [Countable L] (F : ℕ → Field L)

abbrev Total := Σ n, (F n).Y

local instance totalMeas : MeasurableSpace (Total F) := borel _
local instance totalBorel : BorelSpace (Total F) := ⟨rfl⟩

def tag (n : ℕ) : Set (Total F) := range (Sigma.mk n)

def totalIdeal (x : CellBase L) : Set (Set (Total F)) :=
  {A | ∀ n, Sigma.mk n ⁻¹' A ∈ (F n).I x}

def totalRel : Set (CellBase L × Total F) :=
  ⋃ n, (fun p : CellBase L × (F n).Y => (p.1, (⟨n,p.2⟩ : Total F))) '' (F n).R

theorem total_ideal : SigmaIdealField (totalIdeal F) where
  empty x n := (F n).ideal.empty x
  down x _ _ sub h n := (F n).ideal.down x (preimage_mono sub) (h n)
  unions x A h n := by
    rw [preimage_iUnion]
    exact (F n).ideal.unions x _ (fun i => h i n)

theorem total_inv (x y : CellBase L) (h : sameP x y) :
    totalIdeal F x = totalIdeal F y := by
  ext A
  exact forall_congr' fun n => by rw [(F n).inv x y h]

theorem total_ccc (x : CellBase L) : BorelCCC (totalIdeal F) x :=
  countable_ccc (totalIdeal F) x (fun n => (F n).Y) (fun n => (F n).I x)
    (fun n y => (⟨n,y⟩ : Total F)) (fun n =>
      (show Continuous (fun y : (F n).Y => (⟨n,y⟩ : Total F)) from
        @continuous_sigmaMk ℕ (fun i => (F i).Y) (fun i => (F i).top) n).measurable) (fun _ => Iff.rfl)
    (fun n => (F n).ideal.empty x) (fun n => (F n).ccc x)

theorem total_test : BorelPositivity.{0} (totalIdeal F) := by
  intro D _ _ A hm
  let B (n : ℕ) := (fun p : CellBase L × D × (F n).Y =>
    (p.1,p.2.1,(⟨n,p.2.2⟩ : Total F))) ⁻¹' A
  have hB (n : ℕ) : MeasurableSet (B n) :=
    hm.preimage (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((show Continuous (fun y : (F n).Y => (⟨n,y⟩ : Total F)) from
        @continuous_sigmaMk ℕ (fun i => (F i).Y) (fun i => (F i).top) n).measurable.comp (measurable_snd.comp measurable_snd))))
  have e : {q : CellBase L × D | {y | (q.1,q.2,y) ∈ A} ∉ totalIdeal F q.1} =
      ⋃ n, {q | {y | (q.1,q.2,y) ∈ B n} ∉ (F n).I q.1} := by
    ext q
    simp only [totalIdeal,mem_ofPred_eq,not_forall,mem_iUnion]
    rfl
  rw [e]
  exact MeasurableSet.iUnion (fun n => (F n).test D _ (hB n))

theorem total_analytic : AnalyticSet (totalRel F) :=
  AnalyticSet.iUnion fun n => (F n).analytic.image_of_continuous
    (continuous_fst.prodMk (continuous_sigmaMk.comp continuous_snd))

theorem tag_positive (n : ℕ) (x : CellBase L) :
    {y | y ∈ tag F n ∧ (x,y) ∈ totalRel F} ∉ totalIdeal F x := by
  intro h
  apply (F n).positive x
  refine (F n).ideal.down x ?_ (h n)
  exact fun y hy => ⟨mem_range_self y,mem_iUnion.2 ⟨n,⟨(x,y),hy,rfl⟩⟩⟩

theorem total_read (x : CellBase L) (n : ℕ) (y : (F n).Y)
    (h : (x,⟨n,y⟩) ∈ totalRel F) : (x,y) ∈ (F n).R := by
  obtain ⟨k,⟨a,b⟩,ha,he⟩ := mem_iUnion.1 h
  have e : k = n := congrArg (fun p : CellBase L × Total F => p.2.1) he
  subst k
  have ex : a = x := congrArg Prod.fst he
  have ey : b = y := (show Injective (fun y : (F n).Y => (⟨n,y⟩ : Total F)) from
    @sigma_mk_injective ℕ (fun i => (F i).Y) n) (congrArg Prod.snd he)
  rwa [← ex,← ey]

end InvariantsUniversality.LeastSupports.IdealJumpPortable
