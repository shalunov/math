module
public import WeightedTrueBinary16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial Cardinal
open scoped Classical ContDiff
namespace EAC.ResultI.Weighted15.Fan
open Normal14 Return14
variable {n m k:ℕ} {I J:Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
def Live (S:Set (Vec n))(r:Fin 2→Fin n)(A:I→Vec n→L[ℂ]ℂ)(B:J→Vec n→L[ℂ]ℂ):Prop:=
  ∃h:Vec n→ℂ,Smooth h ∧ HasCompactSupport h ∧ wallCurrent S (fun x j=>eval x (coordBase r j)) emptyRows emptyRows h A B≠0
theorem live_swap {S:Set (Vec n)} {r:Fin 2→Fin n} {A:I→Vec n→L[ℂ]ℂ} {B:J→Vec n→L[ℂ]ℂ}
    (h:Live S r A B): Live S r B A:=by
  obtain ⟨f,fs,fk,nz⟩:=h;refine ⟨f,fs,fk,?_⟩
  have e:wallCurrent S (fun x j=>eval x (coordBase r j)) emptyRows emptyRows f A B=
      wallCurrent S (fun x j=>eval x (coordBase r j)) emptyRows emptyRows f B A:=by
    exact congrArg (limUnder atTop) (funext (fun m:ℕ=>leviAction_symm S (fun x j=>eval x (coordBase r j)) emptyRows emptyRows f (wall A (width m)) (wall B (width m))))
  rwa [←e]
theorem coord_of_pair {S:Set (Vec n)}(pr:ClosedPrime S)(L M:Vec n→L[ℂ]ℂ)(ind:Dominant S (fun x=>![L x,M x])):
    ∃r:Fin 2↪Fin n,Dominant S (fun x i=>eval x (coordBase r i)):=by
  suffices at2:AtLeast S id 2 by
    obtain ⟨r,h⟩:=at2;exact ⟨r,by simpa only [coord_base,id_eq] using h⟩
  by_contra no
  let R:=CoordRing S
  letI:(coordIdeal S).IsPrime:=coordPrime S pr
  let P:Fin 2→BP n:=![linearPoly L,linearPoly M]
  let z:Fin 2→R:=fun j=>Ideal.Quotient.mk _ (P j)
  have ev (x:Vec n):(fun i=>eval x (P i))=![L x,M x]:=by funext j;fin_cases j <;>simp [P]
  have ai:AlgebraicIndependent ℂ z:=algebraicIndependent_iff.mpr fun f h=>by
    apply MvPolynomial.funext;intro u
    apply (Eq.trans (ind _ (poly_eval f) ?_ u) (map_zero _).symm)
    intro x xs
    have eq:=congrArg (atPoint S x xs) h;rw [comp_aeval_apply,map_zero] at eq
    change eval (fun j=>eval x (P j)) f=0 at eq
    rwa [ev] at eq
  have bad:=ai.cardinalMk_le_trdeg.trans (coordinate_degree (d:=1) S pr no)
  rw [Cardinal.mk_fin] at bad;norm_num at bad

theorem true_two_fans {S:Set (Vec n)}(pr:ClosedPrime S)(up:¬AtLeast S id 3)
    (w:Fin n→ℕ)(wp:∀i,0<w i)(act:∀x∈S,∀t:ℂ,t≠0→weightScale w t x∈S)
    (e:Fin m↪Fin n)(p:I→Fin m→ℚ)(g:Fin k↪Fin n)(q:J→Fin k→ℚ)
    (i j:I)(l h:J)(edge:NewtonWall p i j)(edge':NewtonWall q l h)
    {a b:ℕ}(ap:0<a)(bp:0<b)(wa:∀s,w (e s)=a)(wb:∀s,w (g s)=b)
    (ind:Dominant S (fun x=>![(blockRow e p i-blockRow e p j) x,(blockRow g q l-blockRow g q h) x])):
    ∃r:Fin 2↪Fin n,Dominant S (fun x s=>eval x (coordBase r s)) ∧ Live S r (blockRow e p) (blockRow g q):=by
  let A:=blockRow e p;let B:=blockRow g q
  let L:=A i-A j;let M:=B l-B h
  obtain ⟨r,dom⟩:=coord_of_pair pr L M ind
  obtain ⟨f,fs,fk,_,pos⟩:=binary_pair_active pr up (coordBase r) dom L M ind
  have init:Live S r (binary L) (binary M):=by
    refine ⟨fun x=>(f x:ℂ),fs,fk.comp_left Complex.ofReal_zero,?_⟩
    intro zero;rw [zero] at pos;exact lt_irrefl _ pos
  have mat:=block_global w b g q wb
  have bm:GlobalWeights w b (binary M):=by
    intro x t s;fin_cases s
    · change blockRow g q l (weightScale w t x)-blockRow g q h (weightScale w t x)=t^b*(blockRow g q l x-blockRow g q h x);rw [mat x t l,mat x t h,mul_sub]
    · simp [binary]
  have first:Live S r A (binary M):=replace_true_edge pr up r dom w wp act e p (binary M) i j edge ap bp wa bm init
  have second:Live S r B A:=replace_true_edge pr up r dom w wp act g q A l h edge' bp ap wb (block_global w a e p wa) (live_swap first)
  exact ⟨r,dom,live_swap second⟩
end EAC.ResultI.Weighted15.Fan
end
