module
public import OrdinaryGraphStokes16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ContDiff ComplexConjugate
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Toric16.General16
variable {p a d e:ℕ}{W:Set (Point (a+1))}{L:Layout W d}
abbrev FourField (p:ℕ):=Fin p→Fin p→Fin p→Fin p→Vec p→ℂ
def BiClosed (F:FourField p):Prop:=(∀i j k l,Smooth (F i j k l)) ∧
  (∀i k a j l y,dz i (F k a j l) y+dz k (F a i j l) y+dz a (F i k j l) y=0) ∧
  (∀i k a j l y,db i (F j l k a) y+db k (F j l a i) y+db a (F j l i k) y=0)
def ordinaryFour (D:Catalogue L)(l₀ l₁:Cut (a+1))(τ:(ℝ×ℝ)→ℝ)(κ:WeightCone (a+1)→ℝ)
    (R:Branch p (a+1)):FourField p:=fun i j k l=>
  fanField D l₀ l₁ τ κ (column R i) (column R j) R k l
private theorem block_swap (D:Catalogue L)(l₀ l₁:Cut (a+1))(τ:(ℝ×ℝ)→ℝ)(κ:WeightCone (a+1)→ℝ)
    (R:Branch p (a+1))(i j k l:Fin p):
    ordinaryFour D l₀ l₁ τ κ R i j k l=ordinaryFour D l₀ l₁ τ κ R k l i j:=by
  funext y;apply congrArg Complex.ofReal;apply integral_congr_ae;apply ae_of_all;intro z
  change hard D l₀ l₁ τ _ _ _ _ z*κ _=hard D l₀ l₁ τ _ _ _ _ z*κ _
  congr 1;unfold hard transverse;apply Finset.sum_congr rfl;intro b _;ring
/-- The real mollified balanced ordinary four-form is closed in BOTH
Wirtinger directions after holomorphic displacement on the actual cylinder. -/
theorem ordinary_biclosed (D:Catalogue L)(m:Model W e)(ih:Fin d)
    (simple:Set.InjOn (fun f:Cut d=>f.ker) D.walls)(l₀ l₁:Cut (a+1))(τ:(ℝ×ℝ)→ℝ)(sf:ContDiff ℝ 1 τ)
    (κ:WeightCone (a+1)→ℝ)(ks:HasCompactSupport κ)(cs:ContDiff ℝ ∞ κ)(R:Branch p (a+1)):
    BiClosed (ordinaryFour D l₀ l₁ τ κ R):=by
  let F:=ordinaryFour D l₀ l₁ τ κ R
  have sm(b c k j:Fin p):ContDiff ℝ ∞ (mollified D l₀ l₁ τ κ (column R b) (column R c) (column R k) (column R j)):=
    mollified_smooth D m l₀ l₁ τ (sf.differentiable one_ne_zero) κ ks cs ..
  have hol (i k j b c:Fin p)(x:Vec p):
     dz i (F b c k j) x+dz k (F b c j i) x+dz j (F b c i k) x=0:=by
    dsimp only [F,ordinaryFour,fanField]
    simp only [read_dz R ((sm _ _ _ _).differentiable (by simp)),←mul_add,←Complex.ofReal_add]
    rw [mollified_cyclic D m ih simple l₀ l₁ τ sf κ ks (cs.of_le (by simp)),Complex.ofReal_zero,mul_zero]
  refine ⟨fun i j k l=>read_smooth R (sm i j k l),?_,?_⟩
  · intro i k a j l y;rw [block_swap _ _ _ _ _ _ k a,block_swap _ _ _ _ _ _ a i,block_swap _ _ _ _ _ _ i k]
    exact hol i k a j l y
  · intro i k a j l y
    have dbre (u b c v w:Fin p):db u (F b c v w) y=conj (dz u (F b c v w) y):=by
      unfold db;congr 2;funext x
      exact Complex.conj_ofReal _
    change db i (F j l k a) y+db k (F j l a i) y+db a (F j l i k) y=0
    simp only [dbre,←map_add,hol,map_zero]
end EAC.ResultI.StrictCone.Newton16
end
