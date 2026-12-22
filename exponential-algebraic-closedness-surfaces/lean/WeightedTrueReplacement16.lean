module
public import WeightedTrueEntries16
public import StrictTrueWallReplace16
public import WeightedFixedSeparator15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ContDiff
namespace EAC.ResultI.Weighted15.Fan
open Shell16
variable {n m:ℕ} {I:Type} {J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
theorem replace_true_edge {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3)
    (r:Fin 2→Fin n) (dom:Dominant S (fun x i=>eval x (coordBase r i)))
    (w:Fin n→ℕ) (wp:∀i,0<w i) (act:∀x∈S,∀t:ℂ,t≠0→weightScale w t x∈S)
    (e:Fin m↪Fin n)(p:I→Fin m→ℚ)(B:J→Vec n→L[ℂ]ℂ)(i j:I)(edge:NewtonWall p i j)
    {a b:ℕ}(ap:0<a)(bp:0<b)(ws:∀k,w (e k)=a)(bw:GlobalWeights w b B)
    (old:∃h:Vec n→ℂ,Smooth h ∧ HasCompactSupport h ∧
      wallCurrent S (fun x k=>eval x (coordBase r k)) emptyRows emptyRows h (binary (blockRow e p i-blockRow e p j)) B≠0):
    ∃h:Vec n→ℂ,Smooth h ∧ HasCompactSupport h ∧
      wallCurrent S (fun x k=>eval x (coordBase r k)) emptyRows emptyRows h (blockRow e p) B≠0:=by
  let P:=coordBase r
  let A:=blockRow e p
  have aw:GlobalWeights w a A:=block_global w a e p ws
  by_contra nope
  push_neg at nope
  have zero:¬ActiveProjection S P A B:=by
    rintro ⟨g,gs,gk,gn,pos⟩
    rw [nope (fun x=>(g x:ℂ)) gs (gk.comp_left Complex.ofReal_zero)] at pos
    exact (lt_irrefl _ pos)
  obtain ⟨f,non,van⟩:=fixed_separator pr up P dom A B zero
  obtain ⟨g,gs,gk,ng⟩:=true_wall_replacement pr up P dom w wp act e p B i j edge ap bp
    (fun x _ t _ k=>aw x t k) (fun x _ t _ k=>bw x t k) ws f van non old ((b:ℝ)/a)
    (div_pos (by exact_mod_cast bp) (by exact_mod_cast ap)) (by
      intro v R K kw ka
      have g:=coordinate_entryLaws K pr up r dom (by simpa only [kw] using act) A (rowSpeed p v)
        (by simpa only [kw,ka] using aw) B b (by simpa only [kw] using bw) R.toMatrixRealization
      simpa only [ka] using g)
  exact ng (nope g gs gk)
end EAC.ResultI.Weighted15.Fan
end
