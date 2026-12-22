module
public import ECCountLogMultiplicity16
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial Matrix
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count Count.HP StrictCone Return14 Toric16 Toric16.General16 Normal14
variable {n d:ℕ}
theorem vertical_spec (P:BP (d+1))(u:Vec d)(t:ℂ):
    (((finSuccEquiv ℂ d P).map (eval u)).eval t)=eval (Fin.cons t u) P:=by
  induction P using MvPolynomial.induction_on with
  | C c => simp [finSuccEquiv_apply]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    cases i using Fin.cases with
    | zero => simp [finSuccEquiv_X_zero,hp]
    | succ j=>simp [finSuccEquiv_X_succ,hp]

set_option maxHeartbeats 1000000 in
theorem finite_fibre_principal {A:Set (Point n)}(m:Model A d)(B:Rows d n):
    ∃D:BP d,D≠0 ∧∀u:Vec d,eval u D≠0→{y:Vec n|(0,y)∈A ∧monMap B y=u}.Finite:=by
  classical
  choose P pn vanish using character_graph_eliminant m.closed m.irred m.codim.2 B
  let f(i:Fin n):=finSuccEquiv ℂ d (P i)
  have nz(i:Fin n):f i≠0:=(finSuccEquiv ℂ d).injective.ne (by simpa using pn i)
  let guard (i:Fin n):= (f i).leadingCoeff
  have gn(i:Fin n):guard i≠0:=Polynomial.leadingCoeff_ne_zero.mpr (nz i)
  refine ⟨∏i,guard i,Finset.prod_ne_zero_iff.mpr (fun i _=>gn i),fun u hu=>?_⟩
  rw [map_prod] at hu
  have fp(i:Fin n):(f i).map (eval u)≠0:=by
    intro eq
    apply Finset.prod_ne_zero_iff.mp hu i (Finset.mem_univ _)
    change eval u ((f i).coeff (f i).natDegree)=0
    have bad:=congrArg (fun q:Polynomial ℂ=>q.coeff (f i).natDegree) eq
    simpa only [Polynomial.coeff_map,Polynomial.coeff_zero] using bad
  let S(i:Fin n):Set ℂ:={z|((f i).map (eval u)).IsRoot z}
  have fS(i:Fin n):(S i).Finite:=((f i).map (eval u)).finite_setOfPred_isRoot (fp i)
  apply (Set.Finite.pi' fS).subset
  rintro y ⟨ya,rfl⟩ j
  exact (vertical_spec (P j) _ _).trans (vanish j _ ya)

theorem many_finite_fibres {W:Set (Point n)}(cl:ClosedG W)(fixed:∀p∈W,p.1=0)(upper:¬AtLeast W Prod.snd (d+1))
    {J:Type} [Fintype J](E:J→Set (Point n))(ec:∀j,ClosedG (E j))(small:∀j,¬AtLeast (E j) Prod.snd d)
    (N:Matrix (Fin d) (Fin n) ℝ)(U:Set (Space d))(op:IsOpen U)(ne:U.Nonempty)(sp:U⊆N.mulVec '' Trop W):
    ∃A⊆W,Model A d ∧∃D:ℕ,0<D ∧∀ᶠ M:Fin d→Vec n in 𝓝 (fun j i=>(N j i:ℂ)),
      ∀m:ℕ,D≤m→∀B:Rows d n,scaledRows B m=M→∀r:Space d,∃u:Vec d,Torus u ∧logvec u=r ∧
      {y:Vec n|(0,y)∈A ∧monMap B y=u}.Finite ∧ ∃e:(Fin d→Fin (m/D))↪Vec n,
        ∀j,(0,e j)∈A ∧ (∀k,(0,e j)∉E k) ∧monMap B (e j)=u:=by
  obtain ⟨A,sub,model,g,t,an,gt,near,wed⟩:=outside_exceptions W cl fixed upper E ec small N U op ne sp
  let S:Set (Vec n):={y|(0,y)∈A ∧∀k,(0,y)∉E k}
  have avoid:PointTest S:=(test_fixed_closed model.closed 0).and (all_test _ fun j=>(test_fixed_closed (ec j) 0).not)
  have tor(y:Vec n)(sy:y∈S):Torus y:=model.closed.1 _ sy.1
  obtain ⟨ε,ep,all⟩:=uniform_branch_box N g t an gt wed S near
  obtain ⟨D,dp,small⟩:=large_grid ε ep
  refine ⟨A,sub,model,D,dp,?_⟩
  filter_upwards [all] with M hh;intro m hm B eq
  let P(u:Vec d):Prop:=∃e:(Fin d→Fin (m/D))↪Vec n,∀j,e j∈S ∧monMap B (e j)=u
  have test:PlaceConstructible (BP d) (fun φ=>P (slot φ)):=test_lifts S avoid tor B _
  have whole(u:Vec d)(ut:Torus u)(e:logvec u=logvec (monMap B (g t))):P u:=by
    obtain ⟨v,bv,rfl⟩:=same_modulus_lift _ _ (mon_torus B gt) ut e
    exact number_of_lifts B _ gt S (dp.trans_le hm) ε ep (eq ▸ hh) v ((add_le_add bv (le_refl _)).trans_lt (small m hm))
  obtain ⟨G,gn,good,_⟩:=modulus_transport P test _ whole
  obtain ⟨H,hn,finite⟩:=finite_fibre_principal model B
  intro r;obtain ⟨u,ut,ur,uh⟩:=torus_norm_points r _ (mul_ne_zero gn hn)
  rw [map_mul] at uh
  obtain ⟨ug,uh⟩:=mul_ne_zero_iff.mp uh
  obtain ⟨e,he⟩:=good u ug
  exact ⟨u,ut,ur,finite u uh,e,fun j=>⟨(he j).1.1,(he j).1.2,(he j).2⟩⟩
end EAC.ResultI.Phase15
end

