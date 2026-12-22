module
public import WeightedSignedInitial15
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
@[expose] public section
noncomputable section
open Set HahnSeries
namespace EAC.ResultI.Weighted15
open Count.HP.Path.Relative.Slab
variable {n:ℕ} {K:Type} [Field K]

local instance : IsDomain (MvPowerSeries (Fin n) K) := NoZeroDivisors.to_isDomain _

abbrev CompletedFrac (K:Type) [Field K] (n:ℕ) :=
  FractionRing (Polynomial (MvPowerSeries (Fin n) K))

def localFraction (u:MvPowerSeries (Fin n) K) : CompletedFrac K n :=
  algebraMap _ _ (Polynomial.C u)

def signedFraction (u:MvPowerSeries (Fin n) K) (a b:Fin n→₀ℕ) : CompletedFrac K n :=
  localFraction u * localFraction (MvPowerSeries.monomial a 1) /
    localFraction (MvPowerSeries.monomial b 1)

def physicalEmbedding (w:Fin n→ℕ) (pos:∀i,w i≠0) : CompletedFrac K n→+*Branch K n :=
  branchField w pos (RingHom.id _) Function.injective_id

theorem embedding_local (w:Fin n→ℕ) (pos:∀i,w i≠0) (u:MvPowerSeries (Fin n) K) :
    physicalEmbedding w pos (localFraction u)=localBranch w pos u := by
  rw [physicalEmbedding,localFraction,branchField_on,total_on_local];rfl

theorem physical_initial (w:Fin n→ℕ) (pos:∀i,w i≠0) (u:MvPowerSeries (Fin n) K)
    (un:MvPowerSeries.coeff 0 u≠0) (a b:Fin n→₀ℕ) :
    let x:=physicalEmbedding w pos (signedFraction u a b)
    x.orderTop=(((Finsupp.weight w a:ℕ):ℤ) - (Finsupp.weight w b:ℕ) : ℤ) ∧
    x.leadingCoeff=residueMonomial (exps a-exps b) (MvPowerSeries.coeff 0 u) := by
  apply signed_local_initial w pos _ u un a b
  have nz : localBranch w pos (MvPowerSeries.monomial b (1:K))≠0 := by
    rw [local_monomial];exact HahnSeries.single_ne_zero (residueMonomial_ne one_ne_zero)
  simp only [signedFraction,map_div₀,map_mul,embedding_local]
  exact div_mul_cancel₀ _ nz

theorem rescale_initial {L:Type} [Field L] (x:HahnSeries ℤ L) {k:ℕ}
    (ox:x.orderTop=(-(k:ℤ):ℤ)) :
    let z:=(HahnSeries.single (1:ℤ) (1:L))^k * x
    z.orderTop=0 ∧ z.coeff 0=x.leadingCoeff := by
  let τ:HahnSeries ℤ L :=HahnSeries.single (1:ℤ) (1:L)
  have pow : τ^k=HahnSeries.single (k:ℤ) 1 := by simp [τ,HahnSeries.single_pow]
  have z : (τ^k*x).orderTop=0 := by
    rw [pow,orderTop_mul,ox,orderTop_single one_ne_zero,←WithTop.coe_add,add_neg_cancel];rfl
  refine ⟨z,?_⟩
  have eq : (τ^k*x).leadingCoeff=(τ^k*x).coeff 0 := by rw [leadingCoeff,z];rfl
  rw [←eq,leadingCoeff_mul,pow,leadingCoeff_of_single,one_mul]

theorem regular_rescale_of_cap {L:Type} [Field L] (x:HahnSeries ℤ L) (k:ℕ)
    (cap:((-(k:ℤ):ℤ):WithTop ℤ)≤x.orderTop) :
    0≤((HahnSeries.single (1:ℤ) (1:L))^k*x).orderTop := by
  rw [single_pow,orderTop_mul,one_pow,orderTop_single one_ne_zero,nsmul_one]
  calc 0 = ((k:ℤ):WithTop ℤ) + ((-(k:ℤ):ℤ):WithTop ℤ) := by rw [←WithTop.coe_add,add_neg_cancel];rfl
       _ ≤ _ := add_le_add_right cap _

end EAC.ResultI.Weighted15
end
