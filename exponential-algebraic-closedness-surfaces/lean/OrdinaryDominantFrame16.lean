module
public import OrdinaryFiniteFrame16
public import TropicalProjectionWalls15
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module MvPolynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Ordinary16
variable {n d:ℕ} {W:Set (Point n)}
theorem generic_dominant (hc:ClosedG W) (B:Rows d n) {w:WeightCone n}
    (ht:w∈Trop W) (gen:realRows B w∈genericRates d):Dominant W (fun p=>monMap B p.2):=by
  classical
  intro f hf zero y
  by_contra ne
  obtain ⟨P,hP⟩:=as_polynomial hf
  have pn:P≠0:=fun e=>ne (by rw [hP,e,map_zero])
  let J:=↥P.support
  have :Nonempty J:=(support_nonempty.mpr pn).to_subtype
  let a:J→Row d:=fun j i=>(j.val i:ℤ)
  let b:J→Row n:=fun j=>rowCompose (a j) B
  have aj:Function.Injective a:=by
    intro i j h;apply Subtype.ext;ext l;have e:((i.val l:ℕ):ℤ)=(j.val l:ℤ):=congrFun h l;exact_mod_cast e
  have distinct {i j:J} (e:wt (b i) w=wt (b j) w):i=j:=by
    apply aj
    by_contra ne
    exact gen (a i-a j) (sub_ne_zero.mpr ne) (by
      rw [wt_sub,sub_eq_zero];simpa only [b,rowCompose_wt] using e)
  have bj:Function.Injective b:=fun i j h=>distinct (congrArg (fun r=>wt r w) h)
  have mono (j:J) (p:Point n) (hp:p∈W):chi (b j) p.2=∏i,(monMap B p.2 i)^(j.val i):=by
    have eq:=congrFun (mon_comp (fun _:Fin 1=>a j) B (hc.1 p hp)) 0
    change chi (b j) p.2=chi (a j) (monMap B p.2) at eq
    simpa [chi,a] using eq
  obtain ⟨i,j,neq,e⟩:=tropical_tie ht b bj (fun j=>P.coeff j.val) (fun j=>mem_support_iff.mp j.property) (fun p hp=>by
    simp_rw [mono _ p hp]
    rw [Finset.sum_coe_sort P.support (fun m=>P.coeff m*∏i,monMap B p.2 i ^ m i)]
    have g:=zero p hp
    rw [hP,eval_eq'] at g
    exact g)
  exact neq (distinct e)

theorem projected_open (A:Rows 2 (d+2)) (hi:Indep A) {W:Set (Point (d+2))} {w:WeightCone (d+2)}
    (ht:w∈RegularFlat W A) (B:Rows d (d+2))
    (inject:∀z∈(realRows A).ker,realRows B z=0→z=0):
    ∃z∈Trop W,realRows B z∈genericRates d:=by
  let H:=(realRows A).ker
  let F: H→ₗ[ℝ]WeightCone d:=(realRows B).comp H.subtype
  have fi:Function.Injective F:=(injective_iff_map_eq_zero F).mpr (fun v h=>Subtype.ext (inject v.val v.property h))
  have fs:Function.Surjective F:=LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by rw [LinearMap.finrank_range_of_inj fi,ker_dimension A hi];simp))
  let e: H≃L[ℝ]WeightCone d:=(LinearEquiv.ofBijective F ⟨fi,fs⟩).toContinuousLinearEquiv
  have wh:w∈H:=regular_ker A (subset_closure ht)
  let q:H:=⟨w,wh⟩
  obtain ⟨U,u,qo,l⟩:=_root_.mem_nhds_iff.mp (locally_full_flat ht)
  let O:Set H:=(Subtype.val) ⁻¹' U
  have op:IsOpen O:=qo.preimage continuous_subtype_val
  obtain ⟨v,⟨z,zo,rfl⟩,generic⟩:=(dense_genericRates d).inter_open_nonempty (e '' O) (e.isOpenMap _ op) ⟨e q,q,l,rfl⟩
  exact ⟨z.val,(u zo z.property).1,generic⟩

/-- Dominant, finite-on-every-fibre and uniformly log-proper monomial
Noether projection for an actual irreducible codimension-two torus set.
Its normal rows are integral. -/
theorem dominant_finite_frame {W:Set (Point (d+2))} (hc:ClosedG W) (ir:Irred W)
    (lo:AtLeast W Prod.snd d) (up:¬AtLeast W Prod.snd (d+1)):
    ∃B:Rows d (d+2),Dominant W (fun p=>monMap B p.2) ∧ ∃C:ℝ,0<C ∧
    (∀p∈W,‖logvec p.2‖≤C*(1+‖logvec (monMap B p.2)‖)) ∧ ∀u,(Prod.snd '' fibre W B u).Finite:=by
  obtain ⟨s,dom⟩:=lo
  obtain ⟨A,hi,⟨w,wt⟩,_⟩:=regular_flat_over hc ir s dom up
  obtain ⟨S,hS,cover⟩:=tropical_flat_cover up
  let L:=fun D:Rows 2 (d+2)=>(realRows D).ker
  let T:=insert (L A) (S.image L)
  have rk (K)(h:K∈T):finrank ℝ K≤d:=by
    rcases Finset.mem_insert.mp h with rfl|h
    · exact (ker_dimension A hi).le
    obtain ⟨N,hN,rfl⟩:=Finset.mem_image.mp h;exact (ker_dimension N (hS _ hN)).le
  obtain ⟨B,inj⟩:=common_frame d T rk
  obtain ⟨z,zt,gen⟩:=projected_open A hi wt B (inj _ (Finset.mem_insert_self ..))
  have ker (x) (xt:x∈Trop W):realRows B x=0→x=0:=by
    obtain ⟨D,sd,h⟩:=cover x xt
    exact inj (L D) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨D,sd,rfl⟩)) x (funext fun i=>(realRows_coord ..).trans (h i))
  obtain ⟨C,cp,bound⟩:=log_proper hc B ker
  exact ⟨B,generic_dominant hc B zt gen,C,cp,bound,fun u=>bounded_toric_points (fibre_closed hc B u) _ (fun p h=>(h.2 ▸ bound p h.1 : ‖logvec p.2‖≤C*(1+‖logvec u‖)))⟩
end EAC.ResultI.StrictCone.Ordinary16
end
