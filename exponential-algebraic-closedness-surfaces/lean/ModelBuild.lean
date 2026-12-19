module
public import Characters
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

open MvPolynomial
variable {K X : Type} [Field K] [Algebra ℂ K] [TopologicalSpace X]
  {n : ℕ} {V : Set (Point n)} {q : (Point n → ℂ) →ₐ[ℂ] K}

theorem restore_monomial (i j : ExpIndex n) {y : Vec n} (hy : Torus y) :
    chi (asRow i - asRow j) y * chi (asRow j) y = ∏ k ∈ i.support, y k ^ i k := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  have h : (∏ k ∈ i.support, y k ^ i k) = ∏ k, y k ^ i k :=
    Finsupp.prod_fintype i (fun k m => y k ^ m) (by simp)
  rw [h]
  exact Finset.prod_congr rfl fun k _ => by
    rw [Pi.sub_apply,← zpow_add₀ (hy k),sub_add_cancel]
    exact zpow_natCast _ _

variable (M : FunctionCurve X (functionField q) (addValue q))

theorem FunctionCurve.recover {F : fiberRing q} (N : ℕ) (e : Fin N ≃ F.support) (j : Fin N)
    (b : X) {y : Vec n} (hy : Torus y) (h : (∑ i, M.ev (F.coeff (e i)) b *
      chi (asRow (e i).val - asRow (e j).val) y) = 0) : M.value b F y = 0 := by
  have he := congrArg (fun z => z * chi (asRow (e j).val) y) h
  simp only [Finset.sum_mul,mul_assoc,restore_monomial _ _ hy,zero_mul] at he
  let f (d : ExpIndex n) := M.ev (F.coeff d) b * ∏ k ∈ d.support, y k ^ d k
  exact ((Finset.sum_coe_sort F.support f).symm.trans
    (e.sum_comp (fun d => f d.val)).symm).trans he

/-- From a smooth model of just the additive function field, recover
a Laurent model. Neither the equation nor its good open is given. -/
theorem build_model (hq : Generic V q) (hv : Hyp V) (hf : Fold V) (hd : AddDim V 1)
    (hr : Realized (addValue q)) : Modeled V := by
  classical
  obtain ⟨X,t,hc,h₁,h₂,⟨M⟩⟩ := hr
  obtain ⟨F,hp,hF⟩ := generic_equation hq hf hd
  obtain ⟨i,j,hi,hj,hne⟩ := support_pair hv.1 hq hp.ne_zero ((hF F).mpr (dvd_refl _))
  let N := Fintype.card F.support
  let e : Fin N ≃ F.support := (Fintype.equivFin F.support).symm
  let k := e.symm ⟨i,hi⟩
  let row := fun l => asRow (e l).val - asRow (e k).val
  refine ⟨0,0,0,X,t,hc,h₁,inferInstance,⟨{
    toParameters := M.toParameters
    N := N
    row := row
    base := k
    normalized := sub_self _
    two := ⟨e.symm ⟨j,hj⟩,fun he => hne (congrArg Subtype.val (e.symm.injective he))⟩
    x := M.point
    c := fun l => M.ev (F.coeff (e l))
    mer := fun a l => M.mer a (addValue q l)
    coeff := fun a l => M.unit a (mem_support_iff.mp (e l).property)
    nonconst := ?_
    oneToOne := M.simple
    equation := ?_ }⟩⟩
  · intro l m hl
    apply M.moves hq hv.2.2.1
    exact fun he => hl (e.injective (Subtype.ext (asRow_inj (sub_left_inj.mp he))))
  · intro a
    filter_upwards [M.localize a hv.1 hq hF] with b hb
    exact ⟨Subsingleton.elim _ _,fun y hy _ hz =>
      hb y hy (M.recover (F := F) N e k b hy hz)⟩
end EAC.ResultI
end
