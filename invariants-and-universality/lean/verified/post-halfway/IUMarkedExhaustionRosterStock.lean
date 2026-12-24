import IUMarkedExhaustionSemidirectStock
import IUMarkedFreezeClassificationClauseIIStock
import Mathlib.Topology.Algebra.MulAction

namespace InvariantsUniversality.MarkedFreeze
open Set Filter Function Topology TopologicalSpace
open Submeasure
open Submeasure.Exhausted (coordinateProduct acting_dist_mul_left)
open MarkedRoster (Base Row R sameBase)
open JPCube (Cantor)
open scoped Classical
noncomputable section
namespace ExhaustionRoster

def finitePerm : Subgroup (Equiv.Perm ℕ) where
  carrier := {p | {i | p i ≠ i}.Finite}
  one_mem' := by change {i : ℕ | (1 : Equiv.Perm ℕ) i≠i}.Finite; simp
  mul_mem' := by
    intro a b ha hb
    exact (ha.union hb).subset fun i hi=>by
      by_cases h : b i=i
      · exact Or.inl (fun he=>hi (by change a (b i)=i; rw [h,he]))
      · exact Or.inr h
  inv_mem' := by
    intro a ha
    exact ha.subset fun i hi h=>hi (by
      change a.symm i=i
      exact a.symm_apply_eq.mpr h.symm)

abbrev K := ↥finitePerm
def K.perm (a : K) : Equiv.Perm ℕ := a.val
@[simp] theorem K.perm_one : (1:K).perm=1 := rfl
@[simp] theorem K.perm_mul (a b : K) : (a*b).perm=a.perm*b.perm := rfl
@[simp] theorem K.perm_inv (a : K) : a⁻¹.perm=a.perm⁻¹ := rfl

theorem finitePerm_eventually_fixed (p : K) : ∃ n : ℕ,∀ i ≥ n,p.perm i=i := by
  obtain ⟨n,hn⟩ := (show {i | p.perm i≠i}.Finite from p.property).bddAbove
  exact ⟨n+1,fun i hi=>by
    by_contra h
    exact Nat.not_succ_le_self n (hi.trans (hn h))⟩

private def code (p : K) : Σ n : ℕ, Fin n→ℕ :=
  ⟨(finitePerm_eventually_fixed p).choose,fun i=>p.perm i⟩

private theorem code_injective : Function.Injective code := by
  intro p q hpq
  have hn : (finitePerm_eventually_fixed p).choose=(finitePerm_eventually_fixed q).choose :=
    congrArg Sigma.fst hpq
  apply Subtype.ext
  apply Equiv.ext
  intro i
  change p.perm i=q.perm i
  by_cases hi : i<(finitePerm_eventually_fixed p).choose
  · have hh := congrArg (fun z : Σ n : ℕ,Fin n→ℕ=>if h : i<z.1 then z.2 ⟨i,h⟩ else i) hpq
    have hj : i<(finitePerm_eventually_fixed q).choose := hn ▸ hi
    simpa [code,hi,hj] using hh
  · exact ((finitePerm_eventually_fixed p).choose_spec i (not_lt.mp hi)).trans
      (((finitePerm_eventually_fixed q).choose_spec i (hn ▸ not_lt.mp hi)).symm)

instance : Countable K := code_injective.countable

instance : TopologicalSpace K := ⊥
instance : DiscreteTopology K := ⟨rfl⟩

def fixesZero : Subgroup K where
  carrier := {p | p.perm 0=0}
  one_mem' := rfl
  mul_mem' := by intro p q hp hq; change p.perm (q.perm 0)=0; rw [show q.perm 0=0 from hq]; exact hp
  inv_mem' := by
    intro p hp
    change p.perm.symm 0=0
    exact p.perm.symm_apply_eq.mpr (show p.perm 0=0 from hp).symm

abbrev K₀ := ↥fixesZero
instance : TopologicalSpace K₀ := ⊥
instance : DiscreteTopology K₀ := ⟨rfl⟩

variable (M : ExhaustionMass)
abbrev CLI := Exhausted.Acting M fixesZero.subtype
abbrev rho : CLI M →*(ℕ→K) := coordinateProduct M fixesZero.subtype

def exceptional (p : ℕ→K) : Set ℕ := {j | (p j).perm 0≠0}

theorem range_rho :
    range (rho M : CLI M → (ℕ→K)) = {p | M.Exh (exceptional p)} := by
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    refine M.exh_mono (show exceptional (rho M x) ⊆ Supp x.left.val from ?_) x.left.property
    intro i hi hc
    have h0 : (x.right i).val.perm 0=0 := (x.right i).property
    apply hi
    change (x.left.val i * (x.right i).val).perm 0=0
    rw [show x.left.val i=1 from hc,one_mul]
    exact h0
  · intro hp
    let a (i : ℕ) : K := if i∈exceptional p then p i else 1
    have ha : M.Exh (Supp a) := M.exh_mono (show Supp a⊆exceptional p from fun i hi=>by
      by_contra hn
      exact hi (ite_eq_right hn)) hp
    let b (i : ℕ) : K₀ := ⟨if i∈exceptional p then 1 else p i,by
      by_cases hi : i∈exceptional p
      · rw [ite_eq_left hi]
        exact fixesZero.one_mem
      · rw [ite_eq_right hi]
        exact Classical.not_not.mp hi⟩
    refine ⟨⟨⟨a,ha⟩,b⟩,?_⟩
    funext i
    change a i * (b i).val = p i
    by_cases hi : i∈exceptional p <;> simp [a,b,hi]

def reorder (p : ℕ→K) (a : Base) : Base := fun i=>
  ⟨(a i).val ∘ (p i).perm.symm,(a i).property.comp (p i).perm.symm.injective⟩

theorem reorder_one (a : Base) : reorder (1 : ℕ→K) a=a := by
  funext i
  apply Subtype.ext
  rfl

theorem reorder_mul (p q : ℕ→K) (a : Base) :
    reorder (p*q) a = reorder p (reorder q a) := by
  funext i
  apply Subtype.ext
  rfl

instance : MulAction (CLI M) Base where
  smul x a := reorder (rho M x) a
  one_smul a := by change reorder (rho M 1) a=a; rw [map_one,reorder_one]
  mul_smul x y a := by
    change reorder (rho M (x*y)) a=reorder (rho M x) (reorder (rho M y) a)
    rw [map_mul,reorder_mul]

theorem reorder_continuous : Continuous (fun p : (ℕ→K)×Base=>reorder p.1 p.2) := by
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  let e (p : ℕ×(ℕ→Cantor)) := p.2 p.1
  have he : Continuous e := continuous_prod_of_discrete_left.mpr fun n=>continuous_apply n
  have ha : Continuous (fun p : (ℕ→K)×Base=>(p.2 i).val) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  have hf : Continuous (fun k : K=>k.perm.symm j) := continuous_of_discreteTopology
  have hb := hf.comp ((continuous_apply i).comp (continuous_fst : Continuous (Prod.fst : (ℕ→K)×Base→_)))
  exact he.comp (hb.prodMk ha)

instance instCLIContinuousSMul : ContinuousSMul (CLI M) Base where
  continuous_smul := reorder_continuous.comp
    ((Exhausted.coordinateProduct_continuous M fixesZero.subtype).comp continuous_fst |>.prodMk continuous_snd)

theorem reorder_head (p : ℕ→K) (a : Base) :
    headDifferences a (reorder p a) = exceptional p := by
  ext i
  change ((a i).val 0 ≠ (a i).val ((p i).perm.symm 0)) ↔ (p i).perm 0≠0
  rw [(a i).property.ne_iff]
  exact not_congr ((p i).perm.eq_symm_apply)

theorem reorder_iff (a b : Base) :
    sameBase a b ↔ ∃ p : ℕ→K,reorder p a=b := by
  constructor
  · intro h
    choose q hq hqv using fun i=>(MarkedRoster.row_comparison_exact (a i) (b i)).mp (h i)
    let q' (i : ℕ) : K := ⟨q i,hq i⟩
    refine ⟨fun i=>(q' i)⁻¹,?_⟩
    funext i
    apply Subtype.ext
    funext j
    change (a i).val ((q i).symm.symm j)=(b i).val j
    rw [Equiv.symm_symm]
    exact hqv i j
  · rintro ⟨p,rfl⟩ i
    refine (MarkedRoster.row_comparison_exact _ _).mpr
      ⟨((p i)⁻¹).perm,((p i)⁻¹).property,?_⟩
    intro j
    rfl

theorem exhaustionOrbit_iff (I : BorelNatIdeal)
    (hI : ∀ s : Set ℕ, I.small s ↔ M.Exh s) (a b : Base) :
    IdealHead I a b ↔ ∃ p : CLI M,p • a=b := by
  constructor
  · rintro ⟨hbase,hhead⟩
    obtain ⟨v,rfl⟩ := (reorder_iff a b).mp hbase
    rw [reorder_head] at hhead
    obtain ⟨p,rfl⟩ := show v∈range (rho M : CLI M→(ℕ→K)) from
      (range_rho M).symm ▸ (hI (exceptional v)).mp hhead
    exact ⟨p,rfl⟩
  · rintro ⟨p,rfl⟩
    change IdealHead I a (reorder (rho M p) a)
    refine ⟨(reorder_iff _ _).mpr ⟨_,rfl⟩,?_⟩
    rw [reorder_head,hI]
    exact show rho M p∈{v | M.Exh (exceptional v)} from (range_rho M) ▸ mem_range_self p

end ExhaustionRoster
end
end InvariantsUniversality.MarkedFreeze

#print axioms InvariantsUniversality.MarkedFreeze.ExhaustionRoster.range_rho
#print axioms InvariantsUniversality.MarkedFreeze.ExhaustionRoster.exhaustionOrbit_iff
#print axioms InvariantsUniversality.MarkedFreeze.ExhaustionRoster.instCLIContinuousSMul
