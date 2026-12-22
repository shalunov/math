module
public import WeightedClockJetBank16
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.Clock
open Count.HP.Path.Relative.Slab Wronskian16 AddMonoidAlgebra
variable {K:Type}[Field K][Algebra ℂ K]
theorem clock_jets_base {F:Type}[Field F][Algebra F (T K)]
    (δ:Derivation ℂ K K)(Δ:Derivation F (T K) (T K))(rd:∀p:K[X],Δ (inc p)=inc (pder δ p))
    {N:ℕ}(r γ:Fin N→T K)(nz:Matrix.det (fun i (j:Fin N)=>jet Δ (r i) (γ i) j.val)≠0):
    ∀ᶠt in nearClock,Matrix.det (fun i (j:Fin N)=>jet δ (repClock (r i) t) (repClock (γ i) t) j.val)≠0:=by
  obtain ⟨d,dd⟩:=time_derivation δ
  have eq (x:T K):Δ x=d x:=by
    obtain ⟨p,q,m,fr⟩:=fraction_monic x
    have nq:inc q≠0:=fun h=>m.ne_zero (inc_inj (h.trans (map_zero (algebraMap K[X] (T K))).symm))
    rw [(eq_div_iff nq).mpr fr,Derivation.leibniz_div,Derivation.leibniz_div,rd,rd,dd,dd]
  have jm (i:Fin N)(j:ℕ):jet d (r i) (γ i) j=jet Δ (r i) (γ i) j:=by
    induction j with
    | zero=>rfl
    | succ j ih=>simp only [jet,ih,eq]
  apply physical_jet_minor δ d dd
  simpa only [jm] using nz

/-- Uniformly one square invertible *actual specialized* minor for the entire
support of the residual, not just whichever single monomial survives cancellation. -/
theorem residual_physical_minor {F E:Type}[Field F][Field E][Algebra F (T K)][Algebra F E]
    [Algebra (T K) E][IsScalarTower F (T K) E]
    (δ:Derivation ℂ K K)(Δ:Derivation F (T K) (T K))(rd:∀p:K[X],Δ (inc p)=inc (pder δ p))
    (D:Derivation F E E)(com:∀a:T K,D (algebraMap (T K) E a)=algebraMap _ _ (Δ a))
    (con:∀v:E,D v=0→∃y:F,v=algebraMap _ _ y){b:ℕ}
    (φ:LaurentRing (T K) b→ₐ[T K]E)(inj:Function.Injective φ)
    (lg:∀a:Row b,∃r:T K,D (φ (single a 1))=algebraMap _ _ r*φ (single a 1))
    (P:LaurentRing (T K) b)(pn:P≠0):
    ∃N:ℕ,0<N ∧ ∃J:Fin N≃↥P.coeff.support,∃r:Fin N→T K,
    (∀i,D (φ (single (J i).val 1))=algebraMap _ _ (r i)*φ (single (J i).val 1)) ∧
    ∀ᶠt in nearClock,Matrix.det (fun i (j:Fin N)=>jet δ (repClock (r i) t) (repClock (P.coeff (J i).val) t) j.val)≠0:=by
  classical
  let S:=P.coeff.support
  have non:S.Nonempty:=by
    by_contra! hz;apply pn;ext i;change P.coeff i=0;apply Finsupp.notMem_support_iff.mp;change i∉S;rw [hz];simp
  let N:=Fintype.card ↥S
  let J:Fin N≃↥S:=(Fintype.equivFin ↥S).symm
  let α:Fin N→Row b:=fun i=>(J i).1
  let γ:Fin N→T K:=fun i=>P.coeff (α i)
  choose r lr using fun i=>lg (α i)
  refine ⟨N,Fintype.card_pos_iff.mpr non.to_subtype,J,r,lr,?_⟩
  apply clock_jets_base δ Δ rd r γ
  apply jet_minor Δ D com con φ inj α (Subtype.val_injective.comp J.injective) γ r _ lr
  intro i;exact Finsupp.mem_support_iff.mp (J i).2
end EAC.ResultI.Weighted15.Leaf16.Clock
end
