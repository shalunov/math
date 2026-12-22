module
public import WeightedDeepColumnCenters16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Matrix AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Spread Wronskian16 Count.HP.Path.Relative.Slab
variable {S K E I:Type}[CommRing S][IsDomain S][Field K][Field E]{k:ℕ}
theorem generic_columns (σ:I→S→+*E){g:S→+*K}(Q:∀a:K,Display g a)(inj:Function.Injective g)
    (Y:I→Multiplicative (Row k)→*E)(G H:LaurentRing K k){ι:Type}[Fintype ι](X Z P:ι→LaurentRing K k)
    (ident:∀i,X i=Z i*G+P i*H):
    let f:=sLaurent σ Q Y
    ∃h:S,h≠0 ∧∀p:I,σ p h≠0→f G p=0→∀i,f (X i) p=f (P i) p*f H p:=by
  intro f
  let φ:=sLaurentHom σ Q inj Y
  have er(T:LaurentRing K k):φ T=germHom (goodFilter σ) (f T):=sLaurent_read σ Q inj Y T
  have each(i:ι):∀ᶠp in goodFilter σ,f (X i) p=f (Z i) p*f G p+f (P i) p*f H p:=by
    apply Germ.coe_eq.mp
    change germHom (goodFilter σ) (f (X i))=_
    have eq:=ident i
    rw [←er,eq,map_add,map_mul φ (Z i) G,map_mul φ (P i) H,er (Z i),er G,er (P i),er H];rfl
  obtain ⟨h,nz,ok⟩:=(cut_iff σ).mp (Filter.eventually_all.mpr each)
  refine ⟨h,nz,fun p hp ze i=>?_⟩
  have hh:=ok p hp i;simpa only [ze,mul_zero,zero_add] using hh
end EAC.ResultI.Weighted15.Leaf16.First
end

