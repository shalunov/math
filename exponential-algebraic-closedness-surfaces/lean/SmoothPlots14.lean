module
public import JointSmooth14
public import ClockedImages14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.FibreJoint14
open Geo SurfaceSigns SurfaceCount Generic14 Capture14 ManyCapture14 ManyJet14 HorizontalChain14
variable {I : Type} {p n : ℕ} {b : Bool}

theorem bounded_of_smooth {k B : ℕ} {f : Space (p+1)→ℝ} {t : ℝ}
    (hs : Smooth (p*k+1) (leaf f t) {z | cube z})
    (hb : ∀a : HP.Index p,(∀i,a i≤k) → ∀z,cube z →
      |SurfaceSigns.mixed (leaf f t) (letters p a) z| ≤ B) : Bounded k B f t := by
  let F := leaf f t
  let T : Data p := fun a => SurfaceSigns.mixed F (letters p a)
  have eq : tab f t = T := funext (tab_eq f t)
  unfold Bounded
  rw [eq]
  refine ⟨?_,hb⟩
  intro a ha x y hx hy t ht
  let z := mix x y t
  have hz : cube z := segment hx hy ht
  have hl := length_letters p k a (fun i => (ha i).le)
  have h1 : Smooth 1 (T a) {z | cube z} :=
    Smooth.mixed (cube_open p) _ (hs.lower (by omega))
  have hd := (h1 z hz).differentiableAt (by simp)
  have hm : HasDerivAt (mix x y) (y-x) t := by
    apply hasDerivAt_pi.mpr; intro i
    simpa only [mix,Pi.sub_apply,one_mul] using (((hasDerivAt_id' t).mul_const (y i-x i)).const_add (x i))
  have HH j : (fderiv ℝ (T a) z) (axis j) = T (bump a j) z := by
    change Uniform.SurfaceSigns.part (T a) z j = _
    rw [← delta_eq_part hd]
    exact mixed_perm (cube_open p) (letters_bump a j) (hs.lower (by simpa using Nat.succ_le_succ hl)) hz
  have out := hd.hasFDerivAt.comp_hasDerivAt t hm
  rw [Uniform.Slope14.linear_expand] at out
  simp_rw [HH] at out
  exact out

/-- True joint C^m on an entire active transverse cube for all but uniformly
finitely many time coordinates. Both languages and unrestricted finite input
and output dimensions. No smoothness of a selected time-slot map is assumed. -/
theorem smooth_fibres [Fintype I] (un : Scalar b) {g : (I→ℝ)→Space (p+1)→Space n}
    (hg : Minor14.enc b g) {act : (I→ℝ)→ℝ→Prop} (hp : Test b act) (m B : ℕ)
    (hs : ∀ x t,unit t → act x t → ∀v,cube v →
      ContDiffAt ℝ (p*(6*m+3)+1 : ℕ) (fun w : Space p => g x (Local.put t w)) v)
    (hb : ∀ x t,unit t → act x t → ∀j (a:HP.Index p),(∀i,a i≤6*m+3) → ∀v,cube v →
      |SurfaceSigns.mixed (fun w : Space p => g x (Local.put t w) j) (letters p a) v| ≤ B) :
    Away (fun x t => unit t → act x t → ∀v,cube v → ContDiffAt ℝ m (g x) (Local.put t v)) := by
  obtain ⟨K,H⟩ := (cuts un hp).both (Away.all fun j => joint_smooth (f:=fun x w => g x w j) un (hg j) m)
  refine ⟨K,fun x => ?_⟩
  obtain ⟨s,hs',E⟩ := H x
  refine ⟨s,hs',fun t ht hu ha v hv => ?_⟩
  obtain ⟨sp,js⟩ := E t ht
  apply contDiffAt_pi.mpr
  intro j
  apply js j hu _ v hv
  refine ⟨B,?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds hu,local_active sp ha] with z hz he
  exact bounded_of_smooth (fun w hw => (contDiffAt_pi.mp (hs x z hz he w hw)) j) (hb x z hz he j)

end EAC.ResultI.Count.HP.Uniform.FibreJoint14
end
