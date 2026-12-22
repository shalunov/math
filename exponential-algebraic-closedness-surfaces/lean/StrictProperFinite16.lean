module
public import StrictIntegralSheets16
public import StrictMarkedPreparation16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.Toric16.FiniteAtlas
open Kummer Normal14 StrictCone Newton EAC.ResultI.Toric16.Cauchy Blow
variable {d:ℕ} {S:Type} [CommRing S] [IsDomain S] [Algebra ℂ S]
  [Algebra (BP d) S] [IsScalarTower ℂ (BP d) S] [FaithfulSMul (BP d) S]
  [Module.Finite (BP d) S] [Algebra.FiniteType ℂ S]

/-- All generic complex places of a finite Noether domain lift against
equal-dimensional analytic charts, with arbitrary prescribed finitely
many integral functions jointly monomialized. The primitive root is
chosen by the input sample rather than by picking an arbitrary sheet. -/
theorem proper_places {J:Type} [Fintype J] (x:J→S) (xn:∀j,x j≠0):
    ∃D:BP d,D≠0 ∧ ∀p:Vec d,∀{I:Type} (F:Ultrafilter I) (v:I→Vec d)
      (ω:I→S→ₐ[ℂ]ℂ), Tendsto v F (𝓝 p) → (∀i,overPlace (MvPolynomial.aeval (R:=ℂ) (v i)) (ω i)) →
      (∀ᶠi in F, MvPolynomial.eval (v i) D≠0) →
      ∃b:Vec d→Vec d,b 0=p ∧ AnalyticAt ℂ b 0 ∧ ∃g:J→Vec d→ℂ,
        (∀j,AnalyticAt ℂ (g j) 0 ∧ IsMonomial (g j)) ∧
        (∀ᶠz in 𝓝 0,Torus z→∃η:S→ₐ[ℂ]ℂ,overPlace (MvPolynomial.aeval (R:=ℂ) (b z)) η ∧ ∀j,η (x j)=g j z) ∧
        ∃t:I→Vec d,Tendsto t F (𝓝 0) ∧ (b∘t)=ᶠ[F]v ∧ ∀ᶠi in F,∀j,g j (t i)=ω i (x j):=by
  classical
  choose H hn y hy using fun j=>(Algebra.IsIntegral.isIntegral (R:=BP d) (x j)).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero (xn j))
  let z (q:Bool×J):S:=if q.1 then y q.2 else x q.2
  obtain ⟨w,formula⟩:=primitive_coordinate_form (R:=BP d) (S:=S)
  choose c nc Q eq using fun q=>formula (z q)
  let P:=minpoly (BP d) w
  have iw:IsIntegral (BP d) w:=Algebra.IsIntegral.isIntegral w
  obtain ⟨L,nL,U,V,bez⟩:=discrim P (minpoly.irreducible iw) (minpoly.natDegree_pos iw).ne'
  let T:(Option (Bool×J))⊕J→BP d:=Sum.elim (fun q=>q.elim L c) H
  have nt:∀j,T j≠0:=by
    rintro (q|j)
    · cases q with
      | none=>exact nL
      | some q=>exact nc q
    · exact hn j
  let D:=∏q,c q
  refine ⟨D,Finset.prod_ne_zero_iff.mpr (fun q _=>nc q),?_⟩
  intro p I F v ω lim over active
  obtain ⟨B,B0,aB,mT,l,lt,bl⟩:=simultaneous_germ T nt p F v lim
  obtain ⟨s,sp,m,mp,h,ah,fac,_⟩:=bezout_chart P (minpoly.monic iw) L U V bez B aB (mT (.inl none))
  let b:=B∘adjusted s m
  have bz:b 0=p:=by simp [b,adjusted_zero s mp,B0]
  have ab:AnalyticAt ℂ b 0:=AnalyticAt.comp (f:=adjusted s m) ((adjusted_zero s mp).symm ▸ aB) (adjusted_an _ _ _)
  have mt (j):IsMonomial (fun t=>MvPolynomial.eval (b t) (T j)):=mon_scale_power (mT j) s sp m mp
  have roots:∀ᶠt in 𝓝 (0:Vec d),∀y,height P (b t,y)=∏q,(y-h q t):=by
    filter_upwards [ball_mem_nhds (0:Vec d) (show 0<rad by norm_num [rad])] with t ht;exact fac t ht
  obtain ⟨t,tt,tl⟩:=power_lift s sp m mp l lt
  have bt:(b∘t)=ᶠ[F]v:=bl.mono fun i e=>by change B (adjusted s m (t i))=v i;rw [tl];exact e
  have chooseRoot:∀ᶠi in F,∃r,ω i w=h r (t i):=by
    filter_upwards [tt.eventually roots,bt] with i rs e
    have rz:height P (b (t i),ω i w)=0:=by rw [show b (t i)=v i from e];exact map_root (over i) w P (minpoly.aeval ..)
    rw [rs] at rz
    obtain ⟨r,_,v⟩:=Finset.prod_eq_zero_iff.mp rz;exact ⟨r,sub_eq_zero.mp v⟩
  obtain ⟨r,pr⟩:=F.eventually_exists_iff.mp chooseRoot
  have ar:AnalyticAt ℂ (h r) 0:=ah r _ (mem_ball_self (by norm_num [rad]))
  have actual:∀ᶠt in 𝓝 0,∃η:S→ₐ[ℂ]ℂ,overPlace (MvPolynomial.aeval (R:=ℂ) (b t)) η ∧ η w=h r t:=by
    filter_upwards [roots] with t rs
    apply lift_minroot w
    rw [Polynomial.eval₂_eq_eval_map]
    change height P (b t,h r t)=0;rw [rs];apply Finset.prod_eq_zero (Finset.mem_univ r);simp
  choose g ag match' using fun q=>integral_value b (h r) ab ar w (z q) (c q) (Q q) (eq q) (mt (.inl (some q))) actual
  have all:=eventually_all.mpr match'
  have ns:=eventually_all.mpr (fun q=>mon_nonzero _ (mt (.inl (some q))))
  have valid:∀ᶠt in 𝓝 0,Torus t→∃η:S→ₐ[ℂ]ℂ,overPlace (MvPolynomial.aeval (R:=ℂ) (b t)) η ∧ ∀q,η (z q)=g q t:=by
    filter_upwards [actual,all,ns] with t ac mat nz tor
    obtain ⟨η,o,ew⟩:=ac
    exact ⟨η,o,fun q=>(mat q η o ew (nz q tor)).symm⟩
  refine ⟨b,bz,ab,fun j=>g (false,j),fun j=>⟨ag _,?_⟩,valid.mono (fun t q ht=>?_ ),t,tt,bt,?_⟩
  · have e:∀ᶠ t in 𝓝 0,g (false,j) t*g (true,j) t=MvPolynomial.eval (b t) (H j):=by
      apply torus_uniqueness ((ag _).mul (ag _)) (AnalyticAt.comp (f:=b) (polynomial_analytic _ _) ab)
      filter_upwards [valid] with t e tor
      obtain ⟨η,o,real⟩:=e tor
      change g (false,j) t*g (true,j) t=MvPolynomial.eval (b t) (H j)
      rw [←real,←real];change η (x j)*η (y j)=_;rw [←map_mul,←hy,o];rfl
    exact mon_factor (ag _) (ag _) (mt (.inr j)) e
  · obtain ⟨η,o,real⟩:=q ht;exact ⟨η,o,fun j=>real (false,j)⟩
  filter_upwards [tt.eventually all,pr,bt,active] with i mat wr ba live;intro j
  have atbase:b (t i)=v i:=ba
  apply mat (false,j) (ω i) (atbase.symm ▸ over i) wr
  rw [atbase];change MvPolynomial.eval (v i) (∏q,c q)≠0 at live
  rw [map_prod] at live;exact Finset.prod_ne_zero_iff.mp live _ (Finset.mem_univ _)
end EAC.ResultI.Toric16.FiniteAtlas
end
