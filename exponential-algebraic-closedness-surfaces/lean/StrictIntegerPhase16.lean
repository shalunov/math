module
public import StrictToricPlaceCharts16
public import StrictResidualPhase16
public import OrdinaryDominantFrame16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Matrix MvPolynomial
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas Normal14
variable {n d:ℕ} {W:Set (Point n)} {J:Type} [Fintype J]
theorem exception_marker_all {d:ℕ} {A:Set (Point n)} (fib:Model A d) (fix:∀p∈A,p.1=0)
    (E:J→Set (Point n)) (ec:∀j,ClosedG (E j)) (small:∀j,¬AtLeast (E j) Prod.snd d):
    ∃Q:MvPolynomial (Coord n) ℂ,(∃p∈A,eval (coords p) Q≠0)∧
       ∀p∈A,eval (coords p) Q≠0→∀j,p∉E j:=by
  classical
  choose f pf live vanish using fun j=>small_separator fib.closed fix (ec j) fib.codim.1 (small j)
  have rep(j:J):∃Q:MvPolynomial (Coord n) ℂ,∀p:Point n,f j p.2=eval (coords p) Q:=by
    obtain ⟨Q,eq⟩:=as_polynomial ((pf j).comp (fun z:Coord n→ℂ=>fun k=>z (.inr k)) (fun j=>Poly.x (Sum.inr j)))
    exact ⟨Q,fun p=>eq (coords p)⟩
  choose Q eq using rep
  have ind(j:J):Q j∉vanishing A:=by obtain ⟨p,pa,pn⟩:=live j;exact fun h=>pn ((eq _ _).trans (h p pa))
  have :(vanishing A).IsPrime:=vanishing_prime fib.irred
  have prod:(∏j,Q j)∉vanishing A:=by
    intro bad;obtain ⟨j,_,h⟩:=Ideal.IsPrime.prod_mem_iff.mp bad;exact ind j h
  change ¬∀p∈A,eval (coords p) (∏j,Q j)=0 at prod
  push Not at prod;refine ⟨_,prod,?_⟩
  intro p pa nz j pj
  rw [map_prod] at nz
  exact (Finset.prod_ne_zero_iff.mp nz j (Finset.mem_univ _)) ((eq _ _).symm.trans (vanish j _ (by simpa only [←fix p pa,Prod.mk.eta] using pj)))


theorem dim_of_character {k:ℕ} (m:Model W k) (B:Rows d n) (dom:Dominant W (fun p=>monMap B p.2)):d≤k:=by
  classical
  apply with_generic m.irred;intro K _ _ _ q hq
  have lo:AtLeast W (fun p=>monMap B p.2) d:=⟨Function.Embedding.refl _,dom⟩
  have up:ran q (fun p=>monMap B p.2)⊆(geom K).closure (ran q Prod.snd):=by
    rintro _ ⟨i,rfl⟩;exact character_closure m.closed m.irred.1 hq _
  have le: (d:Cardinal)≤k:=(rank_low m.closed hq (fun i=>signal_regular (character (B i))) lo).trans (((geom K).cRk_mono up).trans (((geom K).cRk_closure _).le.trans (rank_bound hq m.codim.2)))
  exact_mod_cast le

/-- A full open patch in the character image supplies a genuine
holomorphic local right inverse through every prescribed real modulus
tuple on one component, with every lower exceptional locus avoided. -/
theorem integer_phase (W:Set (Point n)) (cl:ClosedG W) (fix:∀p∈W,p.1=0) (upper:¬AtLeast W Prod.snd (d+1))
    (E:J→Set (Point n)) (ec:∀j,ClosedG (E j)) (small:∀j,¬AtLeast (E j) Prod.snd d)
    (B:Rows d n) (U:Set (Space d)) (op:IsOpen U) (ne:U.Nonempty) (patch:U⊆realRows B '' Trop W):
    ∃A⊆W,Model A d ∧∀r:Space d,∃u:Vec d,logvec u=r ∧∃g:Vec d→Vec n,AnalyticAt ℂ g u∧
        ∀ᶠ v in 𝓝 u,(0,g v)∈A∧(∀j,(0,g v)∉E j)∧monMap B (g v)=v:=by
  classical
  obtain ⟨v,uv,gen⟩:=(dense_genericRates d).inter_open_nonempty U op ne
  obtain ⟨z,tz,vz⟩:=patch uv
  obtain ⟨C,cp,cover⟩:=finite_closed_components W cl
  rw [cover,trop_finite_union C (fun A=>A) (fun A ha=>(cp _ ha).1.1)] at tz
  obtain ⟨A,ha,za⟩:=mem_iUnion₂.mp tz
  have sub:A⊆W:=fun p hp=>cover ▸ mem_iUnion₂.mpr ⟨_,ha,hp⟩
  have fx(p)(pa:p∈A):p.1=0:=fix p (sub pa)
  have up:¬AtLeast A Prod.snd (d+1):=by rintro ⟨f,h⟩;exact upper ⟨f,fun _ pf van=>h _ pf (fun p pa=>van p (sub pa))⟩
  obtain ⟨k,kd,m⟩:=intrinsic_model (cp _ ha).1 (cp _ ha).2 ⟨0,fx⟩ up
  have dom:=Ordinary16.generic_dominant m.closed B za (vz ▸ gen)
  have model:Model A d:=(le_antisymm kd (dim_of_character m B dom)) ▸ m
  obtain ⟨Q,⟨p,pa,pn⟩,exc⟩:=exception_marker_all model fx E ec small
  let F(y:Vec n):=eval (Sum.elim (0:Vec n) y) Q
  have fpoly:Poly F:=(poly_eval Q).comp _ (fun k=>by cases k with | inl i=>exact Poly.c 0 | inr i=>exact Poly.x i)
  obtain ⟨P,ep⟩:=as_polynomial fpoly
  have ok:∃p∈A,eval p.2 P≠0:=⟨p,pa,fun h=>pn (by rw [←show F p.2=eval (coords p) Q by simp [F,coords,fx p pa],ep,h])⟩
  obtain ⟨a,D,dn,section0⟩:=marked_toric_chart model B dom P ok
  refine ⟨A,sub,model,fun r=>?_⟩
  obtain ⟨u,hu,rho⟩:=phase_norm_points r D dn
  obtain ⟨g,an,stay⟩:=section0 u hu
  have a0:a=0:=fx _ stay.self_of_nhds.1
  subst a;refine ⟨u,funext rho,g,an,?_⟩
  filter_upwards [stay] with v hv
  exact ⟨hv.1,exc _ hv.1 (fun eq=>hv.2.1 ((ep _).symm.trans eq)),hv.2.2⟩
end EAC.ResultI.Phase15
end
