module
public import WeightedResidualGerms16
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra AddMonoidAlgebra Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.Spread.OldArc
open Count.HP.Path.Relative.Slab Clock Wronskian16 StrictCone
variable {R:Type}[CommRing R][IsDomain R][Algebra ℂ R]{b k:ℕ}{x y:Fin k→R}
def centerChar (p:OldArc x y)(z:Fin b→R):Multiplicative (Row b)→*ℂ where
  toFun a:=Complex.exp (p.η 0 (weightArg z a.toAdd))
  map_one':=by change Complex.exp (p.η 0 (weightArg z 0))=1;simp [weightArg]
  map_mul' a c:=by
    change Complex.exp (p.η 0 (weightArg z (a.toAdd+c.toAdd)))=_
    simp only [weightArg,Pi.add_apply,add_zsmul,Finset.sum_add_distrib,map_add,Complex.exp_add]
theorem pair_center_cut (B:DifferentialLeaf R)(z:Fin b→R){F:Type}[Field F][Algebra F (T B.L)]
    {G H:LaurentRing (T B.L) b}{M:ℕ}(k₀:PairBank G H M)(J:Type)[Fintype J](β:J→T B.L)(ν:J→Fin k₀.h):
    let col:=fun i=>algebraMap (T B.L) (LaurentRing (T B.L) b) (β i)*k₀.H (ν i)
    let rhs:=fun i=>algebraMap (T B.L) (LaurentRing (T B.L) b) (β i)*k₀.B (ν i)
    ∃cut:R[X],cut≠0 ∧∀p:OldArc x y,p.readC cut≠0→valF B z G p 0=0→
      ∀i,valF B z (col i) p 0=valF B z (rhs i) p 0*valF B z H p 0:=by
  classical
  intro col rh
  let lh:=fun i=>algebraMap (T B.L) (LaurentRing (T B.L) b) (β i)*k₀.A (ν i)
  let σ:OldArc x y→R[X]→+*ℂ:=OldArc.readC
  let Y(p:OldArc x y):=centerChar p z
  let e:=sLaurentHom σ (displayTime B) (embedTime_inj B) Y
  let f(P:LaurentRing (T B.L) b)(p:OldArc x y):=valF B z P p 0
  have val(P):e P=germHom (goodFilter σ) (f P):=sLaurent_read σ (displayTime B) (embedTime_inj B) Y P
  have one(i:J):∀ᶠp in goodFilter σ,f (col i) p = f (lh i) p*f G p+f (rh i) p*f H p:=by
    apply Germ.coe_eq.mp
    change germHom (goodFilter σ) (f (col i))=_
    have eq:col i=lh i*G+rh i*H:=by dsimp only [col,lh,rh];rw [←k₀.pair _];ring
    rw [←val,eq,map_add,map_mul e (lh i) G,map_mul e (rh i) H,val (lh i),val G,val (rh i),val H];rfl
  obtain ⟨c,ne,ok⟩:=(cut_iff σ).mp (Filter.eventually_all.mpr one)
  refine ⟨c,ne,?_⟩;intro p g zero i
  have h:=ok p g i;change _= _ * valF B z G p 0+ _ at h;simpa only [zero,mul_zero,zero_add] using h
end EAC.ResultI.Weighted15.Leaf16.Spread.OldArc
end
