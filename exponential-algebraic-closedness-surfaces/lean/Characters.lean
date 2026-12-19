module
public import Localization
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

open MvPolynomial
variable {K X : Type} [Field K] [Algebra ℂ K] [TopologicalSpace X]
  {n : ℕ} {V : Set (Point n)} {q : (Point n → ℂ) →ₐ[ℂ] K}

theorem FunctionCurve.moves [Nonempty X]
    (M : FunctionCurve X (functionField q) (addValue q)) (hq : Generic V q) (hf : Free V)
    {i j : Row n} (hne : i ≠ j) (c : ℂ) :
    ¬ ∀ a, ∀ᶠ b in 𝓝[≠] a, lin i (M.point b) - lin j (M.point b) = c := by
  intro h
  let r := i - j
  let P : MvPolynomial (Coord n) ℂ :=
    (∑ k, C (r k : ℂ) * MvPolynomial.X (Sum.inl k)) - C c
  have hP (x y : Vec n) : eval (coords (x,y)) P = lin r x - c := by
    simp [P,lin,coords]
  let d : functionField q := (∑ k, (r k : functionField q) * addValue q k) -
    algebraMap ℂ (functionField q) c
  have he : aeval (liftCoord q) P = C d := by
    simp only [P,map_sub,map_sum,map_mul,aeval_X,aeval_C,map_intCast,d,liftCoord,
      Sum.elim_inl,IsScalarTower.algebraMap_apply ℂ (functionField q) (fiberRing q)]
    simp [MvPolynomial.algebraMap_eq]
  have hd : d = 0 := by
    by_contra hn
    obtain ⟨a⟩ := ‹Nonempty X›
    have hg := M.specialize a P
    rw [he,atGerm,eval₂Hom_C] at hg
    have hu := (M.unit a hn).2
    have hu' : ∀ᶠ b in 𝓝[≠] a, M.ev d b ≠ 0 := by
      rw [← M.at_zero a,eventually_map]; exact hu
    have heq : ∀ᶠ b in 𝓝[≠] a, M.ev d b = eval (coords (M.point b,0)) P :=
      (Germ.coe_eq.mp hg).mono fun b hb => congrFun hb 0
    have : (𝓝[≠] a).NeBot := by rw [← M.at_zero a]; infer_instance
    obtain ⟨b,hb,he',hm⟩ := (hu'.and (heq.and (h a))).exists
    apply hb
    rw [he',hP,sub_eq_zero,← hm]
    simp [lin,r,sub_mul,Finset.sum_sub_distrib]
  have hq0 : q (fun p => eval (coords p) P) = 0 := by
    rw [q_eval]
    have hz := congrArg (fiberEval q) he
    rw [hd,map_zero,map_zero,comp_aeval_apply] at hz
    simpa only [eval_lift] using hz
  obtain ⟨p,hp,hne'⟩ := (hf r (sub_ne_zero.mpr hne) c).1
  exact hne' (sub_eq_zero.mp ((hP p.1 p.2).symm.trans (hq.2 _ (poly_eval P) hq0 p hp)))

abbrev ExpIndex (n : ℕ) := Fin n →₀ ℕ
def asRow (d : ExpIndex n) : Row n := fun i => d i

theorem asRow_inj : Function.Injective (asRow (n := n)) := by
  intro a b h
  ext i
  exact Int.ofNat_injective (congrFun h i)

theorem support_pair (hc : ClosedG V) (hq : Generic V q)
    {F : fiberRing q} (hn : F ≠ 0) (hz : fiberEval q F = 0) :
    ∃ i j, i ∈ F.support ∧ j ∈ F.support ∧ i ≠ j := by
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hn)
  by_contra h
  have hs : F.support = {i} := by
    ext j
    rw [Finset.mem_singleton]
    exact ⟨fun hj => by_contra fun he => h ⟨j,i,hj,hi,he⟩,fun e => e.symm ▸ hi⟩
  have hy (j : Fin n) : q (fun p => p.2 j) ≠ 0 := by
    intro he
    obtain ⟨p,hp⟩ : V.Nonempty := by
      by_contra hn'
      exact one_ne_zero ((map_one q).symm.trans (hq.1 1 (fun p hp => (hn' ⟨p,hp⟩).elim)))
    exact (hc.1 p hp j) (hq.2 _ (Poly.x (Sum.inr j : Coord n)) he p hp)
  change eval₂ (functionField q).val.toRingHom (fun j => q (fun p => p.2 j)) F = 0 at hz
  rw [eval₂_eq,hs,Finset.sum_singleton] at hz
  have hn' : (functionField q).val.toRingHom (F.coeff i) ≠ 0 :=
    fun he => (mem_support_iff.mp hi) (Subtype.ext he)
  exact mul_ne_zero hn' (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hy j)) hz
end EAC.ResultI
end
