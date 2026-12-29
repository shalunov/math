import RR.ModelEdgeOrder
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Representation
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart Radius
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {R : Real M} {a : Frame M} {T : Tower a} {i j k n p q : N M}

theorem cut_step (u : Good a R) (T : Tower a) (n i : N M) :
    ev (cut T R n i) ≤ cut T R (S n) i ∧ cut T R (S n) i ≤ S (ev (cut T R n i)) := by
  constructor
  · apply (total _ _).resolve_right
    intro l
    rcases (cut_spec T R (S n) i).1 with h|h
    · rw [h,pow_step] at l
      exact nlt (double_le (cut_bound _ _ _ _)) l
    obtain ⟨p,w⟩ := parity (cut T R (S n) i)
    exact nlt (cut_le (.inr ((edge_parent u w).1 h))) (child_small w l)
  rcases (cut_spec T R n i).1 with h|h
  · rw [h,← pow_step]
    exact ll (cut_bound _ _ _ _) (.inr (next _))
  exact cut_le (.inr ((children _ _ _ _ _).2.2.1.mpr h))

theorem cut_scale (u : Good a R) (T : Tower a) (n i p : N M) :
    stretch (cut T R n i) p ≤ cut T R (plus n p) i ∧
    S (cut T R (plus n p) i) ≤ stretch (S (cut T R n i)) p := by
  apply D.ind (r:=fun t => stretch (cut T R n i) t ≤ cut T R (plus n t) i ∧
    S (cut T R (plus n t) i) ≤ stretch (S (cut T R n i)) t) _ _ _ p
  · let t := Num.norm (V.root M)
    have c := cutD (T:=T) (R:=R) ((Num.const n).add t) (Num.const i)
    exact ((stretchD (Num.const _) t).le c).and (c.s.le (stretchD (Num.const _) t))
  · rw [p0,stretch_zero,stretch_zero]
    exact ⟨refl _,refl _⟩
  intro t ih
  rw [ps,stretch_s,stretch_s]
  have h := cut_step u T (plus n t) i
  refine ⟨ll (double_le ih.1) h.1,ll (monoS h.2) ?_⟩
  rw [← evS]
  exact double_le ih.2

def points (T : Tower a) (R : Real M) : Fn M :=
  fun z => cp (cut T R (hi z) (lo z)) (S (cut T R (hi z) (lo z)))

theorem points_inside (T : Tower a) (R : Real M) : Inside (points T R) := by
  let z := Num.norm (V.root M)
  have c := cutD (T:=T) (R:=R) z.hi z.lo
  exact graph_exists (c.cp c.s)

theorem cube (T : Tower a) (R : Real M) : Rounding.Cube (points T R) := by
  intro i n
  simp only [points,lo_cp,hi_cp]
  exact cut_bound _ _ _ _

theorem brackets (u : Good a R) (T : Tower a) : Brackets (points T R) := by
  refine ⟨points_inside _ _,fun i n => ?_,fun i n m => ?_⟩
  · simp only [points,lo_cp,hi_cp]
    exact refl _
  simp only [points,lo_cp,hi_cp]
  rcases total n m with w|w
  · obtain ⟨p,rfl⟩ := apart w
    rw [comm n p,stretch_assoc,comm p n]
    exact stretch_mono _ (ll (cut_scale u T n i p).1 (.inr (next _)))
  obtain ⟨p,rfl⟩ := apart (le_of_lt w)
  rw [comm m p,stretch_assoc,comm p m]
  exact stretch_mono _ (ll (.inr (next _)) (cut_scale u T m i p).2)

end RR.Internal.Representation
