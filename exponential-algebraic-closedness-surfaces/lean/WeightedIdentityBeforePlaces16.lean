module
public import WeightedResidualBank16
public import WeightedActualMonomialTags16
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra AddMonoidAlgebra Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Wronskian16
open Count.HP.Path.Relative.Slab
variable {F K E:Type}[Field F][Field K][Field E][Algebra F K][Algebra F E][Algebra K E][IsScalarTower F K E]{b:ℕ}
/-- The differentiated full-column polynomial, before taking any physical place. -/
def columnJet (δ:Derivation F K K)(r:Row b→K)(P:LaurentRing K b)(s:ℕ):LaurentRing K b:=
  ∑i∈P.coeff.support,single i (jet δ (r i) (P.coeff i) s)
theorem iterated_finite_sum {I:Type}(D:Derivation F E E)(S:Finset I)(v:I→E)(s:ℕ):
    D^[s] (∑i∈S,v i)=∑i∈S,D^[s] (v i):=by
  induction s with
  | zero=>rfl
  | succ s ih=>simp only [Function.iterate_succ_apply',ih,map_sum]

theorem true_column_jet (δ:Derivation F K K)(D:Derivation F E E)
    (h:∀c:K,D (algebraMap K E c)=algebraMap _ _ (δ c))(φ:LaurentRing K b→ₐ[K]E)
    (r:Row b→K)(tags:∀i:Row b,D (φ (single i 1))=algebraMap K E (r i)*φ (single i 1))
    (P:LaurentRing K b)(s:ℕ):φ (columnJet δ r P s)=D^[s] (φ P):=by
  have read (a:Row b)(c:K):φ (single a c)=algebraMap K E c*φ (single a 1):=by
    rw [←φ.commutes c,←map_mul];congr 1
    change single a c=AddMonoidAlgebra.single 0 c*AddMonoidAlgebra.single a 1
    rw [AddMonoidAlgebra.single_mul_single,zero_add,mul_one]
  have eq:=congrArg φ (sum_coeff_single P)
  change φ (∑i∈P.coeff.support,single i (P.coeff i))=φ P at eq
  rw [map_sum] at eq
  rw [←eq,iterated_finite_sum, columnJet, map_sum]
  apply Finset.sum_congr rfl;intro i _;rw [read i (jet _ _ _ _),read i (P.coeff i),factored_jet δ D h _ _ _ (tags i)]

/-- Crucially this is an algebraic identity over the original clock field, not
an equality on its faithful auxiliary meromorphic realization. -/
theorem identity_before_places (δ:Derivation F K K)(D:Derivation F E E)
    (h:∀c:K,D (algebraMap K E c)=algebraMap _ _ (δ c))(φ:LaurentRing K b→ₐ[K]E)(inj:Function.Injective φ)
    (r:Row b→K)(tags:∀i:Row b,D (φ (single i 1))=algebraMap K E (r i)*φ (single i 1))
    {G R:LaurentRing K b}{M:ℕ}(q:RealizedResidual δ D φ G R M):
    let C:=fun i=>algebraMap K (LaurentRing K b) (q.e.β (q.ix i).2)*q.k.H (q.ix i).1
    q.residual=single q.offset 1*Matrix.det (fun i (j:Fin (q.k.h*q.e.l))=>columnJet δ r (C i) j.val):=by
  intro C
  let Mx:Matrix (Fin (q.k.h*q.e.l)) (Fin (q.k.h*q.e.l)) (LaurentRing K b):=fun i j=>columnJet δ r (C i) j.val
  change q.residual=single q.offset 1*Mx.det
  apply inj;rw [q.wr,map_mul,show φ Mx.det=_ from RingHom.map_det φ.toRingHom Mx]
  congr 2;ext i j
  change D^[j.val] (_*φ _)=φ (columnJet δ r (C i) j.val)
  rw [true_column_jet δ D h φ r tags];congr 1;unfold C;rw [map_mul,φ.commutes]
end EAC.ResultI.Weighted15.Wronskian16
end
