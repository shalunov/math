module
public import WeightedSpatialJetReadout16
public import Mathlib.Algebra.MonoidAlgebra.Lift
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra AddMonoidAlgebra Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.Spread
open Clock Wronskian16 Count.HP.Path.Relative.Slab
variable {S K E:Type}[CommRing S][IsDomain S][Field K][Field E]{I:Type}{b:ℕ}
variable (σ:I→S→+*E){g:S→+*K}(P:∀a:K,Display g a)(inj:Function.Injective g)
variable (Y:I→Multiplicative (Row b)→*E)
def sLaurent (A:LaurentRing K b)(i:I):E:=
  ∑a∈A.coeff.support,spec σ P i (A.coeff a)*Y i (.ofAdd a)
def germHom (F:Filter I):(I→E)→+*Germ F E:=
  {toFun:=Germ.ofFun,map_zero':=rfl,map_one':=rfl,map_add':=by intros;rfl,map_mul':=by intros;rfl}
def sLaurentHom:LaurentRing K b→+*Germ (goodFilter σ) E:=
  let rg:=readGerm σ P inj
  let m:Multiplicative (Row b)→*Germ (goodFilter σ) E:=
    {toFun:=fun a=>Germ.ofFun fun i=>Y i a
     map_one':=Germ.coe_eq.mpr (.of_forall (fun i=>map_one (Y i)))
     map_mul':=fun a b=>Germ.coe_eq.mpr (.of_forall (fun i=>map_mul (Y i) a b))}
  liftNCRingHom rg m (fun _ _=>Commute.all ..)
theorem sLaurent_read (A:LaurentRing K b):
    sLaurentHom σ P inj Y A=germHom (goodFilter σ) (sLaurent σ P Y A):=by
  let S₀:=A.coeff.support
  have eq:=congrArg (sLaurentHom σ P inj Y) (sum_coeff_single A)
  change (sLaurentHom σ P inj Y) (∑i∈S₀,single i (A.coeff i))=_ at eq;rw [map_sum] at eq
  rw [←eq]
  have each(r:Row b)(c:K):sLaurentHom σ P inj Y (single r c)=germHom (goodFilter σ) (fun i=>spec σ P i c*Y i (.ofAdd r)):=by
    unfold sLaurentHom;rw [liftNCRingHom_single];rfl
  simp_rw [each,←map_sum];congr 1;funext i
  exact Finset.sum_apply ..
include inj
theorem sLaurent_sum_single (s:Finset (Row b))(v:Row b→K):
    ∀ᶠi in goodFilter σ,sLaurent σ P Y (∑a∈s,single a (v a)) i=∑a∈s,spec σ P i (v a)*Y i (.ofAdd a):=by
  apply Germ.coe_eq.mp
  change germHom (goodFilter σ) (sLaurent σ P Y _) = _
  rw [←sLaurent_read σ P inj,map_sum]
  have each(a):sLaurentHom σ P inj Y (single a (v a))=germHom (goodFilter σ) (fun i=>spec σ P i (v a)*Y i (.ofAdd a)):=by
    unfold sLaurentHom;rw [liftNCRingHom_single];rfl
  simp_rw [each,←map_sum];apply Germ.coe_eq.mpr;exact .of_forall (fun i=>Finset.sum_apply ..)
theorem sLaurent_det {m:ℕ}(A:Matrix (Fin m) (Fin m) (LaurentRing K b)):
    ∀ᶠi in goodFilter σ,sLaurent σ P Y A.det i=Matrix.det (fun a b=>sLaurent σ P Y (A a b) i):=by
  let B:Matrix (Fin m) (Fin m) (I→E):=fun a b=>sLaurent σ P Y (A a b)
  have be:B.det=fun i=>Matrix.det (fun a b=>sLaurent σ P Y (A a b) i):=by funext i;exact (Pi.evalRingHom _ i).map_det B
  change (sLaurent σ P Y A.det)=ᶠ[goodFilter σ] (fun i=>Matrix.det (fun a b=>sLaurent σ P Y (A a b) i))
  rw [←be] 
  apply Germ.coe_eq.mp
  change germHom (goodFilter σ) (sLaurent σ P Y A.det)=germHom (goodFilter σ) B.det
  rw [←sLaurent_read σ P inj, RingHom.map_det,RingHom.map_det];congr 1;ext a b
  exact sLaurent_read σ P inj Y _
end EAC.ResultI.Weighted15.Leaf16.Spread
end
