module
public import StrictGenericOrdinaryCenter16
@[expose] public section
noncomputable section
open Set Filter Topology Matrix
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Freeze15 Freeze15.Rows FlatSlice16
variable {n m:ℕ} {V W:Set (Point n)} {X:Set (Vec n)}
theorem real_adapted (w:WeightCone m):
    ∃U D:Rows m m,∃I:Set (Fin m),U*D=1 ∧ D*U=1 ∧
      ∀r:Row m,wt (r ᵥ* U) w=0 ↔ ∀j∉I,r j=0:=by
  let f:Row m→ₗ[ℤ]ℝ:=∑i,(LinearMap.proj (R:=ℤ) (φ:=fun _:Fin m=>ℤ) i).smulRight (w i)
  have fp (r:Row m):f r=wt r w:=by simp [f,wt,LinearMap.sum_apply,zsmul_eq_mul]
  obtain ⟨B,I,bi⟩:=Weighted15.integer_adapted_basis f
  obtain ⟨D,ud,du⟩:=Weighted15.row_basis_matrix B
  refine ⟨_,D,I,ud,du,fun r=>?_⟩
  rw [←fp,bi];simp only [Weighted15.basis_row_coeff]

structure ResidualFrame (L:OrdinaryLift V W X) (B:FullBlock L.physical (center L.v)) where
  E:Rows (n-B.h) (n-B.h)
  T:Rows (n-B.h) (n-B.h)
  I:Set (Fin (n-B.h))
  et:E*T=1
  te:T*E=1
  ident:∀q:Row (n-B.h),L.identical (q ᵥ* (E*B.remRows)) ↔ ∀j∉I,q j=0

/-- Extend the existing fixed H coordinates to an integral basis of the
annihilator of the entire leading real patch; the provided H basis and
the frozen Chow evaluations are not changed. The remaining complementary
coordinates detect *precisely* all nonzero rational rows on the leading
real parts. -/
theorem residual_frame (L:OrdinaryLift V W X) (B:FullBlock L.physical (center L.v))
    (b:WeightCone 2) (gen:∀q:Row n,wt q (L.leading b)=0 ↔ L.identical q):
    Nonempty (ResidualFrame L B):=by
  let w:=realRows B.remRows (L.leading b)
  obtain ⟨U,T,I,ut,tu,all⟩:=real_adapted w
  refine ⟨⟨U,T,I,ut,tu,fun q=>?_⟩⟩
  rw [←gen,←Matrix.vecMul_vecMul]
  change wt (rowCompose (q ᵥ* U) B.remRows) (L.leading b)=0 ↔ _
  rw [rowCompose_wt];exact all q

/-- The residual frame can be chosen before *any* submitted mixed records,
since the germ annihilator is intrinsic to the original analytic patch. -/
theorem fixed_frame (L:OrdinaryLift V W X) (B:FullBlock L.physical (center L.v)):
    Nonempty (ResidualFrame L B):=by
  obtain ⟨r,rp,an,nz,clean⟩:=L.real_tests
  have near:=countable_real_near L.v (fun (q:{q:Row n//¬L.identical q}) w=>(wt q.val (L.leading w):ℂ)) rp
    (fun q=>an q.val) nz
  obtain ⟨b,yes,br⟩:=(near.self_of_nhds.and_eventually (Metric.ball_mem_nhds L.v rp)).exists
  exact residual_frame L B b (clean b br yes)
def ResidualFrame.S {L:OrdinaryLift V W X} {B:FullBlock L.physical (center L.v)} (F:ResidualFrame L B):=
  F.E*B.remRows
def ResidualFrame.R {L:OrdinaryLift V W X} {B:FullBlock L.physical (center L.v)} (F:ResidualFrame L B):=
  B.remLift*F.T

theorem ResidualFrame.blocks {L:OrdinaryLift V W X} {B:FullBlock L.physical (center L.v)} (F:ResidualFrame L B):
    F.S*F.R=1 ∧ B.baseLift*B.L+F.R*F.S=1 ∧ B.L*F.R=0:=by
  simp only [S,R]
  refine ⟨?_,?_,?_⟩
  · calc _=F.E*(B.remRows*B.remLift)*F.T:=by simp only [Matrix.mul_assoc]
         _=1:=by rw [B.block_matrix.1,Matrix.mul_one,F.et]
  · calc _=B.baseLift*B.L+B.remLift*(F.T*F.E)*B.remRows:=by simp only [Matrix.mul_assoc]
         _=1:=by rw [F.te,Matrix.mul_one,B.block_matrix.2.1]
  · rw [←Matrix.mul_assoc,B.block_matrix.2.2,Matrix.zero_mul]

theorem ResidualFrame.annihilator {L:OrdinaryLift V W X} {B:FullBlock L.physical (center L.v)}
    (F:ResidualFrame L B) (q:Row n) (b:WeightCone 2)
    (gen:∀p:Row n,wt p (L.leading b)=0 ↔ L.identical p) (hb:realRows B.L (L.leading b)=0):
    L.identical q ↔ ∀j∉F.I,(q ᵥ*F.R) j=0:=by
  rw [←F.ident,←gen,←gen]
  have e:(q ᵥ* B.baseLift) ᵥ* B.L+(q ᵥ*F.R) ᵥ* F.S=q:=by
    rw [vecMul_vecMul,vecMul_vecMul,←vecMul_add,F.blocks.2.1,vecMul_one]
  have zero:wt ((q ᵥ* B.baseLift) ᵥ* B.L) (L.leading b)=0:=by
    change wt (rowCompose (q ᵥ* B.baseLift) B.L) (L.leading b)=0
    rw [rowCompose_wt,hb];simp [wt]
  have eq:=congrArg (fun r:Row n=>wt r (L.leading b)) e
  change wt (_+_) _=wt q _ at eq
  have plus (u v:Row n):wt (u+v) (L.leading b)=wt u (L.leading b)+wt v (L.leading b):=by simp [wt,add_mul,Finset.sum_add_distrib]
  rw [plus,zero,zero_add] at eq
  exact eq.symm ▸ Iff.rfl

theorem ResidualFrame.reduced_variety {L:OrdinaryLift V W X} {B:FullBlock L.physical (center L.v)}
    (F:ResidualFrame L B) {Z:Set (Point n)} (hc:ClosedG Z) (ir:Irred Z) (a:Vec n) (u:Vec B.h)
    (ac:∀p∈Z,p.1=a) (fix:∀p∈Z,monMap B.L p.2=u):
    ClosedG (imageClosure Z F.S) ∧ Irred (imageClosure Z F.S) ∧
      (∀y∈imageClosure Z F.S,affineTor F.R a (monMap B.baseLift u) y∈Z) ∧
      Trop (imageClosure Z F.S)=(realRows F.S) '' Trop Z:=by
  obtain ⟨p,hp⟩:=ir.1
  have ut:Torus u:=fix p hp ▸ mon_torus B.L (hc.1 _ hp)
  apply projected_slice _ _ F.blocks.1 _ _ (mon_torus _ ut) hc ir
  intro y hy;apply Prod.ext (ac y hy).symm
  change monMap B.baseLift u*monMap F.R (monMap F.S y.2)=_
  rw [←fix y hy,←mon_comp _ _ (hc.1 _ hy),←mon_comp _ _ (hc.1 _ hy),
    ←mon_plus _ _ (hc.1 _ hy),F.blocks.2.1,mon_one]
end EAC.ResultI.StrictCone.OrdLift16
end
