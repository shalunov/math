module
public import TropicalCurvePrimitive15
@[expose] public section
noncomputable section
open Set Metric Filter Topology Polynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Curve15
open Normal14
variable {S:Type} [CommRing S] [IsDomain S] [Algebra ℂ S]
    [Algebra (Polynomial ℂ) S] [IsScalarTower ℂ (Polynomial ℂ) S]
    [FaithfulSMul (Polynomial ℂ) S] [Algebra.IsIntegral (Polynomial ℂ) S]
    [Algebra.FiniteType ℂ S] {ι:Type} [Fintype ι]
def placeValues (t:ι→S) (a:S):Set (ι→ℂ):={x|∃ τ:S→ₐ[ℂ]ℂ,τ a≠0 ∧ x=fun i=>τ (t i)}

theorem dense_plane_places (t:ι→S) (a:S) (an:a≠0):
    ∃b:S,b≠0 ∧ IsPreconnected (placeValues t b) ∧ placeValues t b ⊆ placeValues t a:=by
  classical
  let _ : Algebra.FiniteType (Polynomial ℂ) S := .of_restrictScalars_finiteType ℂ _ _
  let _ : Module.Finite (Polynomial ℂ) S := Algebra.IsIntegral.finite
  obtain ⟨w,coord⟩:=primitive_coordinate_form (R:=Polynomial ℂ) (S:=S)
  choose c cn p rel using fun i=>coord (t i)
  let m:=minpoly (Polynomial ℂ) w
  have it:=Algebra.IsIntegral.isIntegral (R:=Polynomial ℂ) w
  obtain ⟨a',na',keep⟩:=avoid_above_nonzero (R:=Polynomial ℂ) a an
  let e:=a' * ∏i,c i
  have en:e≠0:=mul_ne_zero na' (Finset.prod_ne_zero_iff.mpr fun i _=>cn i)
  obtain ⟨h,hn,non⟩:=regular_base m (minpoly.irreducible it) (minpoly.natDegree_pos it) e en
  let T:=h.roots.toFinset
  have nx (z:ℂ):z∉T ↔ h.eval z≠0:=by simp [T,mem_roots hn,IsRoot.def]
  have eh (z:ℂ) (n:z∉T):a'.eval z≠0 ∧ ∀i,(c i).eval z≠0:=by
    have z':= (non z ((nx z).mp n)).1
    rw [show e=a' * ∏i,c i from rfl,eval_mul,eval_prod] at z'
    exact ⟨left_ne_zero_of_mul z',fun i=>Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul z') i (Finset.mem_univ _)⟩
  have conn:=preconnected m (minpoly.monic it) (minpoly.irreducible it) T (fun z n=>(non z ((nx z).mp n)).2)
  let φ (q:ℂ × ℂ) (i:ι):=(slice (p i) q.1).eval q.2 / (c i).eval q.1
  let b:=algebraMap (Polynomial ℂ) S h
  have bn:b≠0:=by simpa only [b,map_zero] using (FaithfulSMul.algebraMap_injective (Polynomial ℂ) S).ne hn
  have rep {τ:S→ₐ[ℂ]ℂ} {x y:ℂ} (o:overPlace (evalAt x) τ) (wy:τ w=y) (g:x∉T):
      (fun i=>τ (t i))=φ (x,y):=by
    funext i;apply (eq_div_iff ((eh x g).2 i)).mpr
    have eq:=congrArg τ (rel i)
    rw [map_mul,o,evalAt_apply,value_plane o,wy] at eq
    exact (mul_comm ..).trans eq
  have eq:φ '' openCurve m T=placeValues t b:=by
    ext y;constructor
    · rintro ⟨q,good,rfl⟩
      obtain ⟨τ,o,wy⟩:=lift_minroot w (evalAt q.1) q.2 (by
        rw [eval₂_eq_eval_map]
        change (Polynomial.map (evalAt q.1).toRingHom m).eval q.2=0
        have E:(evalAt q.1).toRingHom=evalRingHom q.1:=RingHom.ext (fun b=>evalAt_apply _ b)
        rw [E];exact good.2)
      exact ⟨τ,by rw [show τ b=evalAt q.1 h from o _,evalAt_apply];exact (nx _).mp good.1,(rep o wy good.1).symm⟩
    · rintro ⟨τ,tb,rfl⟩
      let x:=τ (algebraMap (Polynomial ℂ) S X)
      have o:=lift_over τ
      have g:x∉T:=(nx x).mpr (by rw [←evalAt_apply,←o];exact tb)
      have v:(slice m x).eval (τ w)=0:=(value_plane o m w).symm.trans ((congrArg τ (minpoly.aeval (Polynomial ℂ) w)).trans (map_zero τ))
      exact ⟨(x,τ w),⟨g,v⟩,(rep o rfl g).symm⟩
  refine ⟨b,bn,eq ▸ conn.image φ ?_,?_⟩
  · apply continuousOn_pi.mpr;intro i
    apply ContinuousOn.div _ _ (fun x hx=>(eh x.1 hx.1).2 i)
    · let u (q:ℂ × ℂ):Vec 1 × ℂ:=(fun _=>q.1,q.2)
      have cont:Continuous u:=by unfold u;fun_prop
      exact (continuous_iff_continuousAt.mpr fun z=>(analytic_eq (p i) z).continuousAt).comp cont |>.continuousOn
    · exact ((c i).continuous.comp continuous_fst).continuousOn
  · rintro y ⟨τ,tb,rfl⟩
    let x:=τ (algebraMap (Polynomial ℂ) S X)
    have o:=lift_over τ
    have g:x∉T:=(nx x).mpr (by rw [←evalAt_apply,←o];exact tb)
    exact ⟨τ,keep _ ((evalAt_apply x a').symm ▸ (eh x g).1) τ o,rfl⟩

theorem principal_places_connected (t:ι→S) (a:S) (an:a≠0):IsPreconnected (placeValues t a):=by
  obtain ⟨b,bn,con,sub⟩:=dense_plane_places t a an
  apply con.subset_closure sub
  rintro _ ⟨τ,_,rfl⟩
  obtain ⟨ω,good,lim⟩:=affine_dense τ b bn
  apply mem_closure_of_tendsto (f:=fun j i=>ω j (t i)) (b:=(Ultrafilter.of (atTop:Filter ℕ):Filter ℕ))
    (tendsto_pi_nhds.mpr fun i=>lim (t i))
  exact Eventually.of_forall (fun j=>⟨ω j,good j,rfl⟩)

end EAC.ResultI.StrictCone.Curve15
end
