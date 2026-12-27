import SeparatedGroup16410
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 40000000
set_option maxRecDepth 15000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {G H : GroupCode M}
variable {Q d e u v w x y z : M.obj}

variable {f : M.obj}

theorem ZeroProjection.reflect (S : ZeroProjection G H d f) (D : MetricCuts G d)
    (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) (q : Radius M) :
    q.small d (M.app f x) (M.app f y) ↔ q.small d x y := by
  have a := (S.reps.map.2 _ hx).1
  have b := (S.reps.map.2 _ hy).1
  have u := S.reps.near _ hx
  have v := S.reps.near _ hy
  exact ⟨zero_transfer D a b hx hy (zero_symm D hx a u) (zero_symm D hy b v) q,
    zero_transfer D hx hy a b u v q⟩

theorem ZeroProjection.cuts (S : ZeroProjection G H d f) (D : MetricCuts G d) : MetricCuts H d := by
  have sub {x} (hx : M.mem x H.carrier) := ((S.part _).mp hx).1
  have pr {x y} (hx : M.mem x H.carrier) (hy : M.mem y H.carrier) :
      H.prod x y = M.app f (G.prod x y) := by
    rw [S.hom.2.2 _ _ (sub hx) (sub hy),((S.part _).mp hx).2,((S.part _).mp hy).2]
  refine ⟨fun _ _ hx hy => D.finite _ _ (sub hx) (sub hy),
    fun _ _ hx hy => D.upper _ _ (sub hx) (sub hy),
    fun _ _ hx hy => D.rounded _ _ (sub hx) (sub hy),
    fun _ hx => D.diag _ (sub hx),
    fun _ _ hx hy => D.symm _ _ (sub hx) (sub hy),
    fun _ _ _ hx hy hz => D.triangle _ _ _ (sub hx) (sub hy) (sub hz),?_,?_⟩
  · intro a x y ha hx hy q
    rw [pr ha hx,pr ha hy,S.reflect D (product_mem G (sub ha) (sub hx))
      (product_mem G (sub ha) (sub hy))]
    exact D.left _ _ _ (sub ha) (sub hx) (sub hy) q
  intro a x y ha hx hy q
  rw [pr hx ha,pr hy ha,S.reflect D (product_mem G (sub hx) (sub ha))
    (product_mem G (sub hy) (sub ha))]
  exact D.right _ _ _ (sub ha) (sub hx) (sub hy) q

def SeparatedCuts (G : GroupCode M) (d : M.obj) : Prop :=
  ∀ x y, M.mem x G.carrier → M.mem y G.carrier → ZeroDist d x y → x = y

theorem ZeroProjection.sep (S : ZeroProjection G H d f) : SeparatedCuts H d := by
  intro x y hx hy z
  obtain ⟨a,r⟩ := (S.part _).mp hx
  obtain ⟨b,t⟩ := (S.part _).mp hy
  exact r.symm.trans ((S.reps.same _ _ a b z).trans t)

theorem ZeroProjection.surj (S : ZeroProjection G H d f) : M.Onto f G.carrier H.carrier := by
  intro x hx
  obtain ⟨a,r⟩ := (S.part _).mp hx
  exact ⟨_,a,r⟩

end IU16410.DouchaMixed
