module
public import TropicalOrderedCone15
public import StrictNormalDense14
public import StrictComplexPlaces14
@[expose] public section
noncomputable section
set_option linter.style.haveILetI false
open Set Filter Topology
namespace EAC.ResultI.StrictCone
variable {K:Type} [Field K] [Algebra ℂ K] {J I:Type} [Fintype J] [Fintype I]

/-- A single common localization faithfully embedded in the generic
field and admitting an ordinary complex evaluation that preserves every
chosen unit and makes all prescribed elements small simultaneously. -/
structure SmallPlace (K:Type) [Field K] [Algebra ℂ K] (z:I→K) (f:J→K) (δ:ℝ) where
  R:Type
  [ring:CommRing R]
  [alg:Algebra ℂ R]
  emb:R→ₐ[ℂ]K
  inj:Function.Injective emb
  eval:R→ₐ[ℂ]ℂ
  unit:∀i,∃u:Rˣ,emb u=z i
  small:∀j,∃r:R,emb r=f j ∧ ‖eval r‖<δ
attribute [instance] SmallPlace.ring SmallPlace.alg

theorem small_complex_place (V:ValuationSubring K) (consts:∀c:ℂ,algebraMap ℂ K c∈V)
    (z:I→K) (nz:∀i,z i≠0) (f:J→K) (van:∀i,f i∈V.nonunits) (δ:ℝ) (pos:0<δ) :
    Nonempty (SmallPlace K z f δ) := by
  classical
  let g (i:I):=if z i∈V then z i else (z i)⁻¹
  have gz (i):g i≠0:=by dsimp [g];split <;> simp [nz]
  have gv (i):g i∈V:=by dsimp [g];split <;> first|assumption|exact (V.mem_or_inv_mem _).resolve_left ‹_›
  let S:=range g∪range f
  let A:=Algebra.adjoin ℂ S
  haveI:Algebra.FiniteType ℂ A:=Algebra.FiniteType.adjoin_of_finite ((finite_range g).union (finite_range f))
  let G (i:I):A:=⟨g i,Algebra.subset_adjoin (Or.inl (mem_range_self i))⟩
  let F (i:J):A:=⟨f i,Algebra.subset_adjoin (Or.inr (mem_range_self i))⟩
  have sub:A.toSubring≤V.toSubring:=by
    intro x hx
    change x∈A at hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with ⟨i,rfl⟩|⟨j,rfl⟩
      · exact gv i
      · obtain ⟨q,_,eq⟩:= (show f j∈((↑):V→K) '' IsLocalRing.maximalIdeal V from V.image_maximalIdeal ▸ van j)
        exact eq ▸ q.property
    | algebraMap c=>exact consts c
    | add _ _ _ _ a b=>exact V.toSubring.add_mem a b
    | mul _ _ _ _ a b=>exact V.toSubring.mul_mem a b
  let mapV:A→+*V:=Subring.inclusion sub
  let M:Ideal A:=Ideal.comap mapV (IsLocalRing.maximalIdeal V)
  haveI:M.IsPrime:=Ideal.comap_isPrime _ _
  have mv (j):F j∈M:=by
    obtain ⟨q,hq,eq⟩:= (show f j∈((↑):V→K) '' IsLocalRing.maximalIdeal V from V.image_maximalIdeal ▸ van j)
    change mapV (F j)∈IsLocalRing.maximalIdeal V
    rw [show mapV (F j)=q from Subtype.ext eq.symm];exact hq
  let Q:=Ideal.Quotient.mkₐ ℂ M
  letI:Algebra.FiniteType ℂ (A⧸M):= .of_surjective Q (Ideal.Quotient.mkₐ_surjective _ _)
  obtain ⟨sg⟩:=Return14.affine_place_exists (A⧸M)
  let τ:=sg.comp Q
  have tau (j):τ (F j)=0:=by change sg (Q _)=0;rw [show Q (F j)=0 from Ideal.Quotient.eq_zero_iff_mem.mpr (mv j),map_zero]
  let h:A:=∏i,G i
  have nh:h≠0:=Finset.prod_ne_zero_iff.mpr (fun i _ e=>gz i (congrArg (fun x:A=>x.val) e))
  obtain ⟨ω,live,lim⟩:=Normal14.affine_dense τ h nh
  have small : ∀ᶠ t in (Ultrafilter.of (atTop:Filter ℕ):Filter ℕ),∀j,‖ω t (F j)‖<δ:=by
    apply eventually_all.mpr;intro j
    have hnorm: Tendsto (fun m=>‖ω m (F j)‖) (Ultrafilter.of (atTop:Filter ℕ):Filter ℕ) (𝓝 0):=by simpa [tau] using (lim (F j)).norm
    exact hnorm.eventually_lt_const pos
  obtain ⟨t,sm⟩:=small.exists
  let σ:=ω t
  let R:=Localization.Away h
  let emb0:R→+*K:=IsLocalization.Away.lift h (g:=A.val.toRingHom) (isUnit_iff_ne_zero.mpr (fun e=>nh (Subtype.ext e)))
  let eval0:R→+*ℂ:=IsLocalization.Away.lift h (g:=σ.toRingHom) (isUnit_iff_ne_zero.mpr (live t))
  have embv (x:A):emb0 (algebraMap A R x)=x.val:=IsLocalization.Away.lift_eq .. 
  have evalv (x:A):eval0 (algebraMap A R x)=σ x:=IsLocalization.Away.lift_eq ..
  let emb:R→ₐ[ℂ]K:={emb0 with commutes':=fun c=>by change emb0 (algebraMap ℂ R c)=_;rw [IsScalarTower.algebraMap_apply ℂ A R,embv];rfl}
  let ev:R→ₐ[ℂ]ℂ:={eval0 with commutes':=fun c=>by change eval0 (algebraMap ℂ R c)=_;rw [IsScalarTower.algebraMap_apply ℂ A R,evalv,σ.commutes]}
  have inj:Function.Injective emb:=by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers h) emb0).mpr
    intro x y
    rw [embv,embv]
    constructor
    · intro eq; simpa only [embv] using congrArg emb0 eq
    · intro eq;exact congrArg _ (Subtype.ext eq)
  refine ⟨⟨R,emb,inj,ev,?_,fun j=>⟨algebraMap A R (F j),embv _,by rw [show ev (algebraMap A R (F j))=σ (F j) from evalv _];exact sm j⟩⟩⟩
  intro i
  have uh:IsUnit (algebraMap A R h):=IsLocalization.Away.algebraMap_isUnit _ 
  have un:IsUnit (algebraMap A R (G i)):=isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem G (Finset.mem_univ i))) uh
  by_cases yes:z i∈V
  · refine ⟨un.unit,?_⟩;rw [IsUnit.unit_spec];exact (embv _).trans (if_pos yes)
  · refine ⟨un.unit⁻¹,?_⟩
    change emb0 ↑(un.unit⁻¹)=z i
    have zz:emb0 ↑un.unit=(z i)⁻¹:=by rw [IsUnit.unit_spec];exact (embv _).trans (if_neg yes)
    have eq:=congrArg emb0 un.unit.inv_val
    rw [map_mul,map_one,zz] at eq
    exact (mul_left_inj' (inv_ne_zero (nz i))).mp (eq.trans (mul_inv_cancel₀ (nz i)).symm)

end EAC.ResultI.StrictCone
end
