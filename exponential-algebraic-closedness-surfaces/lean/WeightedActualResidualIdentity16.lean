module
public import WeightedSpecializedWronskian16
public import WeightedOriginalControlledJets16
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra AddMonoidAlgebra Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.Spread
open Count.HP.Path.Relative.Slab Clock Wronskian16 StrictCone
variable {R:Type}[CommRing R][IsDomain R][Algebra ℂ R]{b k:ℕ}{x y:Fin k→R}
namespace OldArc
def character (p:OldArc x y)(z:Fin b→R):Multiplicative (Row b)→*Mero.M where
  toFun a:=arcExp p.η p.hol (weightArg z a.toAdd)
  map_one':=by
    change arcExp _ _ (weightArg z 0)=1
    have sz:weightArg z 0=0:=by simp [weightArg]
    rw [sz];apply Subtype.ext;apply Mero.eq_germ.mpr;exact .of_forall (fun s=>by change Complex.exp (p.η s 0)=1;simp)
  map_mul' a c:=by
    change arcExp _ _ (weightArg z (a.toAdd+c.toAdd))=_
    have eq:weightArg z (a.toAdd+c.toAdd)=weightArg z a.toAdd+weightArg z c.toAdd:=by
      simp only [weightArg,Pi.add_apply,add_zsmul,Finset.sum_add_distrib]
    rw [eq];apply Subtype.ext;apply Mero.eq_germ.mpr
    exact .of_forall (fun s=>by change Complex.exp (p.η s (_+_))=Complex.exp _*Complex.exp _;rw [map_add,Complex.exp_add])
def realized (B:DifferentialLeaf R)(z:Fin b→R)(T₀:LaurentRing (T B.L) b)(p:OldArc x y):Mero.M:=
  sLaurent OldArc.readM (displayTime B) (fun p:OldArc x y=>p.character z) T₀ p

theorem original_read_identity (B:DifferentialLeaf R)(z:Fin b→R)(u:R)(full:IsFull x y u)
    (unit:B.δ (embedOld B u)=1)(lgen:∀j,B.δ (embedOld B (y j))=embedOld B (y j)*B.δ (embedOld B (x j))):
    letI:=timeAlgebra (Algebra.ofId ℂ B.L)
    letI:=timeAlgebra (Algebra.ofId ℂ Mero.M)
    letI:=timeAlgebra (IsScalarTower.toAlgHom ℂ B.L Mero.M)
    letI:IsScalarTower (T ℂ) (T B.L) (T Mero.M):=time_tower (IsScalarTower.toAlgHom ℂ B.L Mero.M)
    ∀(δ:Derivation (T ℂ) (T B.L) (T B.L))(D:Derivation (T ℂ) (T Mero.M) (T Mero.M))
    (φ:LaurentRing (T B.L) b→ₐ[T B.L]T Mero.M),Function.Injective φ→
    (∀a:Row b,φ (single a 1)=emb Mero.M (∏i,(arcExp B.η B.hol (z i))^(a i)))→
    (∀p:B.L[X],δ (inc p)=inc (pder B.δ p))→(∀p:Mero.M[X],D (inc p)=inc (pder (B.scale • Mero.D) p))→
    (∀c:T B.L,D (algebraMap (T B.L) (T Mero.M) c)=algebraMap _ _ (δ c))→
    ∀{G H:LaurentRing (T B.L) b}{M:ℕ}(q:RealizedResidual δ D φ G H M)(W:R[X]),
    let C:=fun i=>algebraMap (T B.L) (LaurentRing (T B.L) b) (q.e.β (q.ix i).2)*q.k.H (q.ix i).1
    ∃cut:R[X],cut≠0 ∧∀p:OldArc x y,p.readC cut≠0→Mero.D (p.readM W)=1→
      realized B z q.residual p=(arcExp p.η p.hol (weightArg z q.offset)*
      (displayTime B (δ (embedTime B W))).read p.readM^(∑j:Fin (q.k.h*q.e.l),j.val))*
      Matrix.det (ordinaryWronskian Mero.D fun j=>realized B z (C j) p):=by
  classical
  letI:=timeAlgebra (Algebra.ofId ℂ B.L)
  letI:=timeAlgebra (Algebra.ofId ℂ Mero.M)
  letI:=timeAlgebra (IsScalarTower.toAlgHom ℂ B.L Mero.M)
  letI:IsScalarTower (T ℂ) (T B.L) (T Mero.M):=time_tower (IsScalarTower.toAlgHom ℂ B.L Mero.M)
  intro δ D φ inj mon rd rf comp G H M q W C
  let θ(p:OldArc x y):=arcHom p.η p.hol
  let σ:OldArc x y→R[X]→+*Mero.M:=atSlice θ OldArc.clock
  let d:OldArc x y→Derivation ℂ Mero.M Mero.M:=fun _=>Mero.D
  let vel:=speedAt θ d u
  have good(v):CorrectAt σ (displayTime B) δ d vel v:=all_spatial_derivatives B x y u full unit lgen δ rd θ OldArc.clock d OldArc.log v
  let Y(p:OldArc x y):=p.character z
  have logg(a:Row b):∀ᶠp in goodFilter σ,d p (Y p (.ofAdd a))=Y p (.ofAdd a)*d p (spec σ (displayTime B) p (arg B z a)):=by
    filter_upwards [spec_old B θ OldArc.clock (weightArg z a)] with p eq
    change spec σ (displayTime B) p (arg B z a)=_ at eq;rw [eq];exact arcExp_diff ..
  have formal:=identity_before_places δ D comp φ inj (δ ∘ arg B z) (fun i=>by rw [mon];exact clock_monomial_log B z i δ D rd rf) q
  have out:=placed_wronskian σ (displayTime B) (embedTime_inj B) Y δ d vel good (arg B z) logg (embedTime B W) q.residual q.offset C formal
  obtain ⟨c,cn,ok⟩:=(cut_iff σ).mp (out.and (spec_reg σ (displayTime B) (embedTime_inj B) W))
  refine ⟨c,cn,?_⟩;intro p g fr;obtain ⟨e,w⟩:=ok p (p.nz_germ c g)
  apply e;rw [w];exact fr
end OldArc
end EAC.ResultI.Weighted15.Leaf16.Spread
end
