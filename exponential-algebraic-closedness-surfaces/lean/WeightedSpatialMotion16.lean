module
public import WeightedClockDisplays16
public import WeightedSpecializedDerivation16
public import Mathlib.RingTheory.Localization.Algebra
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra
open scoped Classical nonZeroDivisors
namespace EAC.ResultI.Weighted15.Leaf16.Spread
open Clock
variable {R E:Type}[CommRing R][IsDomain R][Algebra ℂ R][Field E][Algebra ℂ E]{k:ℕ}
/-- Reinterpret the universal Kähler cut on any existing analytic curve; the
coordinate map into its function field may have a nonzero kernel. -/
theorem velocity_readout (x y:Fin k→R)(u:R)(full:IsFull x y u)(z:R):
    ∃d:R,d≠0 ∧ ∃h:R,∀(J:Type)[Field J][Algebra ℂ J],∀(φ:R→ₐ[ℂ]J)(der:Derivation ℂ J J),
      φ d≠0→(∀i,der (φ (y i))=φ (y i)*der (φ (x i)))→der (φ z)=(φ h/φ d)*der (φ u):=by
  obtain ⟨d,dn,h,all⟩:=physical_velocity x y u full z
  refine ⟨d,dn,h,?_⟩;intro J ij aj φ D dn lg
  letI:Algebra R J:=φ.toRingHom.toAlgebra
  letI:IsScalarTower ℂ R J:=IsScalarTower.of_algebraMap_eq fun c=>(φ.commutes c).symm
  exact all J (D.compAlgebraMap R) dn lg

variable {I:Type}(B:DifferentialLeaf R)(x y:Fin k→R)(u:R)
  (φ:I→R→ₐ[ℂ]E)(time:I→ℂ)(D:I→Derivation ℂ E E)
def atSlice (φ:I→R→ₐ[ℂ]E)(time:I→ℂ)(i:I):R[X]→+*E:=Polynomial.eval₂RingHom (φ i).toRingHom (algebraMap ℂ E (time i))
def speedAt (φ:I→R→ₐ[ℂ]E)(D:I→Derivation ℂ E E)(u:R)(i:I):E:=D i (φ i u)
theorem restricted_deriv (full:IsFull x y u)(unit:B.δ (embedOld B u)=1)
    (lgen:∀j,B.δ (embedOld B (y j))=embedOld B (y j)*B.δ (embedOld B (x j)))
    (log:∀i j,D i (φ i (y j))=φ i (y j)*D i (φ i (x j)))(z:R):
    ∃d:R,d≠0 ∧∃h:R,B.δ (embedOld B z)=embedOld B h/embedOld B d ∧
      ∀i,φ i d≠0→D i (φ i z)=(φ i h/φ i d)*speedAt φ D u i:=by
  obtain ⟨d,ne,h,vel⟩:=velocity_readout x y u full z
  have dn:embedOld B d≠0:=by simpa using (embedOld_inj B).ne ne
  refine ⟨d,ne,h,?_,fun i hn=>vel E (φ i) (D i) hn (log i)⟩
  simpa only [unit,mul_one] using vel B.L (embedOld B) B.δ dn lgen

theorem spec_old (s:R):∀ᶠi in goodFilter (atSlice φ time),spec (atSlice φ time) (displayTime B) i (emb B.L (embedOld B s))=φ i s:=by
  have hh:=spec_reg (atSlice φ time) (displayTime B) (embedTime_inj B) (C s)
  have eg:embedTime B (C s)=emb B.L (embedOld B s):=by
    change inc ((C s:R[X]).map _)=_;rw [Polynomial.map_C];rfl
  have ea(i):atSlice φ time i (C s)=φ i s:=Polynomial.eval₂_C ..
  simpa only [eg,ea] using hh

theorem slice_old_cut {s:R}(ne:s≠0):∀ᶠi in goodFilter (atSlice φ time),φ i s≠0:=by
  have ea(i):atSlice φ time i (C s)=φ i s:=Polynomial.eval₂_C ..
  simpa only [ea] using regular_cut (atSlice φ time) (C s) (Polynomial.C_ne_zero.mpr ne)

end EAC.ResultI.Weighted15.Leaf16.Spread
end
