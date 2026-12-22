module
public import StrictActualDisplacedFalse16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ContDiff BigOperators
namespace EAC.ResultI.Weighted15.Shell16
open Fan
variable {n m:ℕ}{I:Type}{J:Type*}[Fintype I][Nonempty I][Fintype J][Nonempty J]
theorem common_degrees (w:Fin n→ℕ)(wp:∀i,0<w i):∃L:ℕ,0<L ∧ ∃e:Fin n→ℕ,∀i,w i*e i=L:=by
  let L:=∏i,w i
  have lp:0<L:=Finset.prod_pos (fun i _=>wp i)
  refine ⟨L,lp,fun i=>L/w i,?_⟩;intro i
  exact (Nat.mul_div_cancel' (Finset.dvd_prod_of_mem w (Finset.mem_univ i)))
/-- Actual weighted one-wall replacement: excluding genuine dominant
contacts on a nonempty open forces the displaced full product current to
remain nonzero. Every velocity and all shell data are selected internally.
The only analytic input still supplied externally is equivariance of
the original full threefold current's coordinate entries. -/
theorem true_wall_replacement {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3)
    (P:Fin 2→Normal14.BP n) (dom:Dominant S (fun x i=>eval x (P i)))
    (w:Fin n→ℕ) (wp:∀i,0<w i) (act:∀x∈S,∀t:ℂ,t≠0→weightScale w t x∈S)
    (e:Fin m↪Fin n)(p:I→Fin m→ℚ)(B:J→Vec n→L[ℂ]ℂ)(i j:I)(edge:NewtonWall p i j)
    {a b:ℕ}(ap:0<a)(bp:0<b)(aw:RowWeights S w a (blockRow e p))(bw:RowWeights S w b B)(ws:∀k,w (e k)=a)
    (f:Normal14.BP n)(van:∀x∈goodContacts S (blockRow e p) B,eval x f=0)(non:∃x∈S,eval x f≠0)
    (old:∃h:Vec n→ℂ,Smooth h ∧ HasCompactSupport h ∧
      wallCurrent S (fun x k=>eval x (P k)) emptyRows emptyRows h (binary (blockRow e p i-blockRow e p j)) B≠0)
    (β:ℝ)(be:0<β)(motion:∀v:Fin m→ℝ,∀R:PositiveRealization (displacedThree pr up P dom (blockRow e p) B (rowSpeed p v) 0),
       ∀K:RadiusLaw n,K.w=w→K.a=a→EntryLaws K R.μ R.M β):
    ∃h:Vec n→ℂ,Smooth h ∧ HasCompactSupport h ∧ wallCurrent S (fun x k=>eval x (P k)) emptyRows emptyRows h (blockRow e p) B≠0:=by
  by_contra nope;push_neg at nope
  obtain ⟨v,safe,R,z,cl,F,_,_,_,off,pos⟩:=positive_product_displacement pr up P dom e p B i j edge (speedBad p) (speedBad_proper p) old nope
  obtain ⟨L,lp,ee,deg⟩:=common_degrees w wp
  exact actual_displaced_false pr up P dom w wp act e p v (distinct_of_avoid p safe) B ap bp aw bw ws ee L lp deg f van non R z cl F off pos β be
    (fun k ε ep shift=>motion v R (fixedRadius w ee a L ap lp deg k ep shift) rfl rfl)
end EAC.ResultI.Weighted15.Shell16
end
