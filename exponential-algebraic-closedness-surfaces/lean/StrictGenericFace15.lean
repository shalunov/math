module
public import StrictPermuteVolume15
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Module
namespace EAC.ResultI.StrictCone
variable {d n k : ℕ}

def orient (j:Fin (d+1)) := Equiv.swap (0:Fin (d+1)) j
def faceOrders (C:Rows n (d+1)) (j:Fin (d+1)) : Rows n d := fun i k=>C i (orient j k.succ)
def faceUnits (u:Fin n→Vec (d+1)→ℂ) (j:Fin (d+1)) (i:Fin n) : Vec d→ℂ :=
  (u i ∘ permCoords (orient j).symm) ∘ boundaryInclusion d
def facePoint (j:Fin (d+1)) (z:Vec (d+1)) : Vec d := fun k=>z (orient j k.succ)

theorem oriented_face (j:Fin (d+1)) (z:Vec (d+1)) (hz:z j=0) :
    boundaryInclusion d (facePoint j z) = permCoords (orient j) z := by
  ext l;cases l using Fin.cases with
  | zero=>simp [orient,hz]
  | succ l=>rfl

/-- The new exterior frame and its vanishing-order relation are shared by
every chart on this divisor, even when its boundary coordinate varies by
a permutation from chart to chart. -/
theorem arbitrary_face_frame (P:Matrix (Fin (d+1)) (Fin n) ℂ) (A:Rows n k) (kill:P*castOrders A=0)
    (ν:Fin n→ℤ) (nz:P *ᵥ (fun i=>(ν i:ℂ)) ≠ 0) :
    ∃(Q:Matrix (Fin d) (Fin n) ℂ) (c:ℂ),c≠0 ∧ Q*castOrders (appendOrders ν A)=0 ∧
    ∀(C:Rows n (d+1)) (j:Fin (d+1)) (_:∀i,C i j=ν i) (u:Fin n→Vec (d+1)→ℂ)
      (z:Vec (d+1)) (_:z j=0) (_:∀i,DifferentiableAt ℂ (u i) z),
      c*(Equiv.Perm.sign (orient j):ℤ)*normedVolume P C u z =
        normedVolume Q (faceOrders C j) (faceUnits u j) (facePoint j z) := by
  obtain ⟨Q,c,cn,hq,eq⟩:=simultaneous_divisor_descent P ν A kill nz
  refine ⟨Q,c,cn,hq,?_⟩
  intro C j hC u z hz du
  let e:=orient j
  have z' := oriented_face j z hz
  have comp (i):DifferentiableAt ℂ (u i ∘ permCoords e.symm) (boundaryInclusion d (facePoint j z)) := by
    rw [z'];apply DifferentiableAt.comp _ _ (permCoords e.symm).differentiableAt
    simpa [e] using du i
  have h := eq (fun i l=>C i (e l)) (fun i=>by simpa [e,orient] using hC i) (fun i=>u i ∘ permCoords e.symm) (facePoint j z) comp
  rw [z',permuted_volume P (orient j) C u z du] at h
  have rC : remainingOrders (fun i l=>C i (e l)) = faceOrders C j := rfl
  have rU : (fun i => (u i ∘ permCoords e.symm) ∘ boundaryInclusion d) = faceUnits u j := rfl
  rw [rC,rU] at h
  rw [mul_assoc]
  exact h

theorem order_and_face_nonzero (P:Matrix (Fin (d+1)) (Fin n) ℂ) (A:Rows n k) (kill:P*castOrders A=0)
    (C:Rows n (d+1)) (j:Fin (d+1)) (u:Fin n→Vec (d+1)→ℂ)
    (an:∀i,AnalyticAt ℂ (u i) 0) (un:∀i,u i 0≠0)
    (fr:∃ᶠ z in 𝓝 (0:Vec (d+1)), z j=0 ∧ (∀l,l≠j→z l≠0) ∧ normedVolume P C u z≠0) :
    ∃(Q:Matrix (Fin d) (Fin n) ℂ) (c:ℂ), c≠0 ∧ Q*castOrders (appendOrders (fun i=>C i j) A)=0 ∧
      (∀(D:Rows n (d+1)) (l:Fin (d+1)), (∀i,D i l=C i j) →
        ((P*castOrders D).det≠0 ↔ (Q*castOrders (faceOrders D l)).det≠0)) ∧
      ∃ᶠ y in 𝓝 (0:Vec d), Torus y ∧
        ∀ᶠ t in 𝓝 y,invariantForm Q (chartMonomial (faceOrders C j) (faceUnits u j)) t axis ≠ 0 := by
  obtain ⟨z,hz,_,hv⟩:=fr.exists
  obtain ⟨Q,c,cn,hq,eq⟩:=arbitrary_face_frame P A kill _ (normed_nonzero_column P C u z j hz hv)
  have sn (l:Fin (d+1)) : ((Equiv.Perm.sign (orient l):ℤ):ℂ)≠0 := Int.cast_ne_zero.mpr (Units.ne_zero _)
  refine ⟨Q,c,cn,hq,?_,?_⟩
  · intro D l hD
    let v:=fun _:Fin n=>fun _:Vec (d+1)=>(1:ℂ)
    have h:=eq D l hD v 0 (by simp) (fun _=>differentiableAt_const _)
    have zz : facePoint l (0:Vec (d+1))=0 := rfl
    simp only [normedVolume,zz,cornerJac_zero] at h
    unfold castOrders
    rw [←h]
    simp [cn,sn]
  · let f := facePoint j
    have cf:Continuous f := continuous_pi fun l=>continuous_apply _
    have tend:Tendsto f (𝓝 0) (𝓝 0) := cf.continuousAt
    have near : ∀ᶠ z in 𝓝 (0:Vec (d+1)),∀i,AnalyticAt ℂ (u i) z ∧ u i z≠0 :=
      eventually_all.mpr fun i=>(an i).eventually_analyticAt.and ((an i).continuousAt.eventually_ne (un i))
    apply tend.frequently
    apply (fr.and_eventually near).mono
    rintro x ⟨⟨xj,xs,nv⟩,ok⟩
    let y := f x
    have yt : Torus y := by
      intro l;apply xs; intro bad
      have head : orient j 0=j := Equiv.swap_apply_left ..
      have eq' := (orient j).injective (bad.trans head.symm)
      exact l.succ_ne_zero eq'
    have zx := oriented_face j x xj
    have en : ∀ i,AnalyticAt ℂ (faceUnits u j i) y ∧ faceUnits u j i y≠0 := by
      intro i
      have yp:permCoords (orient j).symm (boundaryInclusion d y)=x := by rw [show boundaryInclusion d y=_ from zx,permCoords_rev]
      exact ⟨(((yp ▸ (ok i).1).comp ((permCoords (orient j).symm).analyticAt _)).comp ((boundaryInclusion d).analyticAt _)),by simpa [faceUnits,yp] using (ok i).2⟩
    let g := chartMonomial (faceOrders C j) (faceUnits u j)
    have nf : invariantForm Q g y axis ≠0 := by
      have v:=eq C j (fun _=>rfl) u x xj (fun i=>(ok i).1.differentiableAt)
      have v' : normedVolume Q (faceOrders C j) (faceUnits u j) y ≠0 := v ▸ mul_ne_zero (mul_ne_zero cn (sn j)) nv
      intro h; apply v'
      have h' := normalized_coefficient Q (faceOrders C j) (faceUnits u j) id y yt (fun i=>(en i).1) (fun i=>(en i).2)
      change invariantForm Q (chartMonomial (faceOrders C j) (faceUnits u j)) y axis=0 at h
      simpa [h,normedVolume] using h'.symm
    refine ⟨yt,?_⟩
    apply (analytic_log_coefficient Q g axis y (chartMonomial_analytic _ _ y yt (fun i=>(en i).1)) ?_).continuousAt.eventually_ne nf
    intro i;exact mul_ne_zero (en i).2 (mon_torus _ yt i)

end EAC.ResultI.StrictCone
end
