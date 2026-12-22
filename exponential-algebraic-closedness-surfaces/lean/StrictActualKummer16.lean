module
public import StrictGenericTrace16
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
open scoped Classical
namespace EAC.ResultI.Toric16.Kummer
open Normal14 StrictCone Newton
variable {d n:ℕ} {K:Type} [Field K] [Algebra ℂ K] {W:Set (Point n)}
  {q:(Point n→ℂ)→ₐ[ℂ]K}

theorem character_place (hc:ClosedG W) (hq:Generic W q) (a:Row n)
    (T:Subalgebra ℂ K) (ω:T→ₐ[ℂ]ℂ) (z:Fin n→T) (b:T)
    (hz:∀i,(z i:K)=q (fun p=>p.2 i)) (hb:(b:K)=q (fun p=>chi a p.2))
    (nz:Torus (fun i=>ω (z i))):ω b=chi a (fun i=>ω (z i)):=by
  let v (p:Point n):Option (Fin n)→ℂ:=fun k=>k.elim (chi a p.2) (fun i=>p.2 i)
  let u:Option (Fin n)→T:=fun k=>k.elim b z
  have hu (i):(u i:K)=q (fun p=>v p i):=by cases i with | none=>exact hb | some i=>exact hz i
  let M (k:Row n) (x:Option (Fin n)→ℂ):=∏i,x (some i)^(k i).toNat
  have mp (k:Row n):Poly (M k):=Poly.finprod Finset.univ _ (fun i=>(Poly.x (some i)).pow _)
  let f (x:Option (Fin n)→ℂ):=x none*M (-a) x-M a x
  have pf:Poly f:=((Poly.x none).mul (mp _)).sub (mp _)
  have den {y:Vec n} (t:Torus y):part (-a) (fun _=>y) 0≠0:=Finset.prod_ne_zero_iff.mpr (fun j _=>pow_ne_zero _ (t j))
  have eq:=poly_trace hq v T ω u hu pf (fun p hp=>sub_eq_zero.mpr ((eq_div_iff (den (hc.1 p hp))).mp (chi_parts a (fun _=>p.2) 0 (hc.1 p hp))))
  rw [chi_parts a (fun _ i=>ω (z i)) 0 nz,eq_div_iff (den nz)]
  exact sub_eq_zero.mp eq

/-- For each dominant integral character projection of full dimension, one
joint analytic unit/monomial chart in the original variety lies exactly over
a full-dimensional explicit Kummer sector of that prescribed projection. -/
theorem actual_sector {V:Set (Point n)} {R:Point n→Prop} (fib:FiberModel V R W)
    (dim:¬AtLeast W Prod.snd (d+1)) (B:Rows d n) (dom:Dominant W (fun p=>monMap B p.2)):
    ∃D:Data d,0<D.2.2.1 ∧ 0<D.2.2.2 ∧ ∃A:Rows n d,∃u:Fin n→Vec d→ℂ,
      (∀i,AnalyticAt ℂ (u i) 0) ∧ (∀i,u i 0≠0) ∧
      ∀ᶠ t in 𝓝 (0:Vec d),Torus t→∃p∈W,
        (∀i,p.2 i=u i t*chi (A i) t) ∧ monMap B p.2=input D t:=by
  classical
  apply with_generic fib.irred
  intro K _ _ _ q hq
  let b:Fin d→K:=fun j=>q (fun p=>monMap B p.2 j)
  have ind:AlgebraicIndependent ℂ b:=indep_of_dominant dom fun _ pf=>q_project fib.closed hq B
    (pf.comp (fun (x:Coord d→ℂ) j=>x (.inr j)) (fun _=>Poly.x _))
  let φ:BP d→ₐ[ℂ]K:=aeval b
  letI : Algebra (BP d) K:=φ.toRingHom.toAlgebra
  letI : IsScalarTower ℂ (BP d) K:=IsScalarTower.of_algebraMap_eq (fun c=>(φ.commutes c).symm)
  letI : FaithfulSMul (BP d) K:=(faithfulSMul_iff_algebraMap_injective ..).mpr (algebraicIndependent_iff_injective_aeval.mp ind)
  have central (j):algebraMap (BP d) K (X j)=b j:=aeval_X _ _
  let z:Fin n→K:=fun i=>q (fun p=>p.2 i)
  have nz (i):z i≠0:=by
    intro h;obtain ⟨p,hp⟩:=fib.irred.1
    exact fib.closed.1 p hp i (hq.2 _ (Poly.x (Sum.inr i : Coord n)) h p hp)
  obtain ⟨D,rp,mp,A,u,au,nu,near⟩:=algebraic_places z nz (generic_alg fib.closed fib.irred dim B hq central)
  refine ⟨D,rp,mp,A,u,au,nu,?_⟩
  have live (i):∀ᶠ t in 𝓝 (0:Vec d),u i t≠0:=(au i).continuousAt.eventually_ne (nu i)
  filter_upwards [near,eventually_all.mpr live] with t h good tt
  obtain ⟨T,ω,Z,base⟩:=h tt
  choose memz vz using Z
  let y (i:Fin n):T:=⟨z i,memz i⟩
  let v:Vec n:=fun i=>ω (y i)
  have tor:Torus v:=fun i=>(vz i).trans_ne (mul_ne_zero (good i) (mon_torus A tt i))
  obtain ⟨a,fix⟩:=fib.fixed
  refine ⟨(a,v),fib.closed.2 _ tor ?_,vz,?_⟩
  · intro f pf hv
    let g (y:Vec n):=f (Sum.elim a y)
    have pg:Poly g:=pf.comp _ (fun k=>by cases k with | inl k=>exact .c _ | inr k=>exact .x _)
    apply poly_trace hq Prod.snd T ω y (fun _=>rfl) pg
    intro p hp;have e:=hv p hp;unfold coords at e;rw [fix p hp] at e;exact e
  funext j
  obtain ⟨mb,vb⟩:=base (X j)
  let c:T:=⟨algebraMap (BP d) K (X j),mb⟩
  have ch:=character_place fib.closed hq (B j) T ω y c (fun _=>rfl) (central j) tor
  exact ch.symm.trans (vb.trans (eval_X _))

end EAC.ResultI.Toric16.Kummer
end
