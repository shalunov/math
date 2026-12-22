module
public import StrictTransverseLevel16
public import StrictPhysicalResidual16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial Matrix
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas Normal14
variable {n:ℕ} {J:Type} [Fintype J]
theorem zero_weight {W:Set (Point n)} (fib:Model W 0) {w:Space n} (hw:w∈Trop W):w=0:=by
  classical
  let f:Fin 0→Vec n→ℂ:=Fin.elim0
  have live(i:Fin n⊕Fin 0):∃p∈W,marks f i p.2≠0:=by
    cases i with
    | inl j=>obtain ⟨p,mem⟩:=fib.irred.1;exact ⟨p,mem,fib.closed.1 _ mem j⟩
    | inr j=>exact j.elim0
  obtain ⟨S,cov⟩:=global_signed_gen fib (marks f) (fun i=>by cases i with | inl j=>exact .x j | inr j=>exact j.elim0) live
  obtain ⟨c,mem,t,et⟩:=span_cover fib S cov w hw
  rw [←et,Subsingleton.elim t 0,map_zero]

theorem exception_marker {A:Set (Point n)} (fib:Model A 1) (fix:∀p∈A,p.1=0)
    (E:J→Set (Point n)) (ec:∀j,ClosedG (E j)) (small:∀j,¬AtLeast (E j) Prod.snd 1):
    ∃Q:MvPolynomial (Coord n) ℂ,(∃p∈A,eval (coords p) Q≠0)∧
       ∀p∈A,eval (coords p) Q≠0→∀j,p∉E j:=by
  classical
  choose f pf live vanish using fun j=>small_separator fib.closed fix (ec j) fib.codim.1 (small j)
  have rep(j:J):∃Q:MvPolynomial (Coord n) ℂ,∀p:Point n,f j p.2=eval (coords p) Q:=by
    obtain ⟨Q,eq⟩:=as_polynomial ((pf j).comp (fun z:Coord n→ℂ=>fun k=>z (.inr k)) (fun j=>Poly.x (Sum.inr j)))
    exact ⟨Q,fun p=>eq (coords p)⟩
  choose Q eq using rep
  have ind(j:J):Q j∉vanishing A:=by obtain ⟨p,pa,pn⟩:=live j;exact fun h=>pn ((eq _ _).trans (h p pa))
  haveI:(vanishing A).IsPrime:=vanishing_prime fib.irred
  have prod:(∏j,Q j)∉vanishing A:=by
    intro bad;obtain ⟨j,_,h⟩:=Ideal.IsPrime.prod_mem_iff.mp bad;exact ind j h
  change ¬∀p∈A,eval (coords p) (∏j,Q j)=0 at prod
  push Not at prod;refine ⟨_,prod,?_⟩
  intro p pa nz j pj
  rw [map_prod] at nz
  exact (Finset.prod_ne_zero_iff.mp nz j (Finset.mem_univ _)) ((eq _ _).symm.trans (vanish j _ (by simpa only [←fix p pa,Prod.mk.eta] using pj)))

theorem marked_curve_of_patch (W:Set (Point n)) (cl:ClosedG W) (fix:∀p∈W,p.1=0) (upper:¬AtLeast W Prod.snd 2)
    (E:J→Set (Point n)) (ec:∀j,ClosedG (E j)) (small:∀j,¬AtLeast (E j) Prod.snd 1)
    (N:Matrix (Fin 1) (Fin n) ℝ) (U:Set (Space 1)) (op:IsOpen U) (ne:U.Nonempty) (sp:U⊆N.mulVec '' Trop W):
    ∃A⊆W,Model A 1∧(∃w∈Trop A,pairing (N 0) w≠0) ∧
      ∃Q:MvPolynomial (Coord n) ℂ,(∃p∈A,eval (coords p) Q≠0)∧∀p∈A,eval (coords p) Q≠0→∀j,p∉E j:=by
  classical
  obtain ⟨u,hu,h0⟩:=(dense_compl_singleton (0:Space 1)).inter_open_nonempty U op ne
  obtain ⟨w,hw,eq⟩:=sp hu
  have nw:pairing (N 0) w≠0:=by
    intro h;apply h0;change u=0;rw [←eq];funext i;rw [Subsingleton.elim i 0];exact h
  obtain ⟨C,cp,cover⟩:=finite_closed_components W cl
  rw [cover,trop_finite_union C (fun A=>A) (fun A ha=>(cp _ ha).1.1)] at hw
  obtain ⟨A,ha,aw⟩:=mem_iUnion₂.mp hw
  have sub:A⊆W:=fun p hp=>cover ▸ mem_iUnion₂.mpr ⟨_,ha,hp⟩
  have fx(p)(hp:p∈A):p.1=0:=fix p (sub hp)
  have up:¬AtLeast A Prod.snd (1+1):=by
    rintro ⟨a,da⟩;apply upper;exact ⟨a,fun h ph van=>da h ph (fun z hz=>van z (sub hz))⟩
  obtain ⟨d,le,model⟩:=intrinsic_model (cp _ ha).1 (cp _ ha).2 ⟨0,fx⟩ up
  have d1:d=1:=by
    by_contra bad;have d0:d=0:=by omega
    have z:=zero_weight (d0 ▸ model) aw;apply nw;rw [z];simp [pairing]
  have fib:Model A 1:=d1 ▸ model
  exact ⟨A,sub,fib,⟨w,aw,nw⟩,exception_marker fib fx E ec small⟩
end EAC.ResultI.Phase15
end
