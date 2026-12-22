module
public import ECCountChowLift16
public import StrictRetainedCells15
public import OrdinaryVisibleSyntax16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
open scoped Classical
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Freeze15 Tropical
variable {q n m a k:ℕ} {B:Set (Vec a)}
theorem encode_weak_cells (V:HExp q (n+1) m)(c:Vec m)(a:Fin m→ℚ)(K:Finset (Finset (Fin m))):
    ∃D:Cells n,∀l:ℝ,0<l→∀x,D.contains l x ↔ x∈Tropical.scale l (⋃I∈K,weakScoreCell V c a I):=by
  classical
  let t:=Fintype.equivFin K
  let J (i:Fin (Fintype.card K)):=↥(t.symm i).val × {j:Fin m // c j≠0}
  let e(i):=Fintype.equivFin (J i)
  let N (i:Fin (Fintype.card K))(j:Fin (Fintype.card (J i))):Space n:=fun u=>(rowScore V ((e i).symm j).1.val u:ℝ)-(rowScore V ((e i).symm j).2.val u:ℝ)
  let d(i:Fin (Fintype.card K))(j:Fin (Fintype.card (J i))):ℝ:=(a ((e i).symm j).2.val-a ((e i).symm j).1.val:ℚ)
  let D:Cells n:=⟨_,fun i=>Fintype.card (J i),N,d⟩
  have eq(i:Fin (Fintype.card K))(x:Space n):x∈weakScoreCell V c a (t.symm i).val ↔ ∀j,∑u,N i j u*x u≤d i j:=by
    have root (j:Fin (Fintype.card (J i))):∑u,N i j u*x u=qaxis (rowScore V ((e i).symm j).1.val-rowScore V ((e i).symm j).2.val) x:=by
      simp [N,qaxis,Rat.cast_sub,Pi.sub_apply]
    constructor
    · intro h j;rw [root];exact h _ ((e i).symm j).1.property _ ((e i).symm j).2.property
    · intro h j hj v nv
      let u:J i:=(⟨j,hj⟩,⟨v,nv⟩)
      have b:=h (e i u);rw [root] at b;simpa [d,u] using b
  refine ⟨D,?_⟩
  intro l lp x;constructor
  · rintro ⟨i,g⟩;refine ⟨l⁻¹ • x,mem_iUnion₂.mpr ⟨_,(t.symm i).property,(eq i _).2 (fun j=>?_)⟩,smul_inv_smul₀ lp.ne' _⟩
    change ∑u,N i j u*(l⁻¹*x u)≤d i j
    simp_rw [show ∀i q:ℝ,i*(l⁻¹*q)=l⁻¹*(i*q) from fun _ _=>by ring,←Finset.mul_sum]
    rw [←div_eq_inv_mul,div_le_iff₀ lp];exact (g j).trans_eq (mul_comm ..)
  · rintro ⟨y,hy,rfl⟩;obtain ⟨I,ik,p⟩:=mem_iUnion₂.mp hy
    let i:=t ⟨I,ik⟩
    have ci:(t.symm i).val=I:=congrArg Subtype.val (t.symm_apply_apply ⟨I,ik⟩)
    have b:=(eq i y).1 (ci.symm ▸ p)
    refine ⟨i,fun j=>?_⟩
    change ∑u,N i j u*(l*y u)≤l*d i j
    simp_rw [show ∀i q:ℝ,i*(l*q)=l*(i*q) from fun _ _=>by ring,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (b j) lp.le
theorem concrete_chow_cells (D:ChowData B n)(inj:Function.Injective D.w)(h:CoordRing B)
    (Y:Set (Vec (a+n)))(valid:∀ω:CoordRing B→ₐ[ℂ]ℂ,ω h≠0→D.valid Y ω)
    (τ:Vec (k+1)→CoordRing B→ₐ[ℂ]ℂ)(v:Space k)(o:Fin D.m→ℤ)(u:Fin D.m→Vec (k+1)→ℂ)
    (repr:CoefficientsOn τ D.A D.Q h (center v) o u)(live:∃j,D.A j≠0):
    let Γ:=valuedSupport D.w (fun i=>if D.A i=0 then 0 else u i (center v)) (fun i=>(o i:ℝ))
    ∃E:Cells n,∀l:ℝ,0<l→∀x,E.contains l x ↔ x∈Tropical.scale l Γ:=by
  intro Γ
  let p:ℝ→Vec (k+1):=fun t:ℝ=>Fin.cons ((t:ℂ)⁻¹) (imagCenter v)
  let G:=fun _:ℝ=>(0:Space (n+1))
  have curve:unaryCurve G:=by intro j α U x t y _ _ hy;exact Uniform.eq (Uniform.c 0) hy
  obtain ⟨i,nz,s,_,atS⟩:=real_frozen D h τ (center v) repr live p (real_clock v) (.of_forall fun _=>rfl) G curve
  let C:FrozenBank B n τ (center v) p (realShift G):=⟨D,h,o,u,repr,i,nz,s,atS⟩
  obtain ⟨K,poly⟩:=C.valued_polyhedra inj Y valid (real_clock v) (.of_forall fun _=>rfl)
  obtain ⟨E,eq⟩:=encode_weak_cells C.data.w C.residue (fun j=>(C.order j:ℚ)) K
  exact ⟨E,fun l lp x=>(eq l lp x).trans (by rw [←poly];rfl)⟩
theorem Cells.encoded_def (D:Cells n){Γ:Set (Space n)}(eq:∀l:ℝ,0<l→∀x,D.contains l x ↔ x∈Tropical.scale l Γ):Local.Def Γ:=by
  apply (D.syntax (Uniform.c 1) (Local.identity n)).congr;intro a
  simpa [Tropical.scale] using eq 1 zero_lt_one a
end EAC.ResultI.Phase15
end
