module
public import ECCountCompactOriginalSlice16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Phase15
open StrictCone StrictCone.OrdLift16 StrictCone.Freeze15 StrictCone.Freeze15.Rows Return14
variable {n:ℕ}{V W:Set (Point n)}{X:Set (Vec n)}{L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}
theorem point_poly_cont {f:(Coord n→ℂ)→ℂ}(pf:Poly f):Continuous (fun p:Point n=>f (coords p)):=by
  induction pf with
  | c c=>exact continuous_const
  | x i=>exact coord_cont i
  | add pf pg a b=>exact a.add b
  | mul pf pg a b=>exact a.mul b
theorem locally_closed_original (cv:ClosedG V):IsLocallyClosed V:=by
  refine ⟨{p|Torus p.2},closure V,(torus_isOpen n).preimage continuous_snd,isClosed_closure,Set.Subset.antisymm (fun _ hp=>⟨cv.1 _ hp,subset_closure hp⟩) ?_⟩
  rintro p ⟨live,near⟩;apply cv.2 p live
  intro f pf vanish
  exact closure_minimal (t:={p:Point n|f (coords p)=0}) vanish (isClosed_eq (point_poly_cont pf) continuous_const) near
def packRows (u:Vec B.h)(v:Vec (n-B.h)):Vec n:=by
  classical
  exact fun i=>if h:i∈B.I then u (B.enum.symm ⟨i,h⟩) else v (B.remEnum.symm ⟨i,h⟩)
theorem packRows_norm (u:Vec B.h)(v:Vec (n-B.h)):‖packRows (B:=B) u v‖=max ‖u‖ ‖v‖:=by
  classical
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg u))).2
    intro i;by_cases h:i∈B.I
    · simpa [packRows,h] using (norm_le_pi_norm u (B.enum.symm ⟨i,h⟩)).trans (le_max_left ‖u‖ ‖v‖)
    · simpa [packRows,h] using (norm_le_pi_norm v (B.remEnum.symm ⟨i,h⟩)).trans (le_max_right ‖u‖ ‖v‖)
  · apply max_le
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2;intro i
      simpa [packRows,(B.enum i).property] using norm_le_pi_norm (packRows (B:=B) u v) (B.enum i).val
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2;intro i
      have hi:(B.remEnum i).val∉B.I:=(B.remEnum i).property
      simpa [packRows,hi] using norm_le_pi_norm (packRows (B:=B) u v) (B.remEnum i).val
def rowH (p:Point n):Vec B.h:=monMap B.L p.2-hVal (B:=B) p.1
def rowR (F:ResidualFrame L B)(c:Vec (n-B.h))(p:Point n):Vec (n-B.h):=c*(monMap F.S p.2-expo (addMap F.S p.1))
def rowD (F:ResidualFrame L B)(c:Vec (n-B.h))(a:ℝ)(p:Point n):Vec n:=packRows ((a:ℂ) • rowH (B:=B) p) (rowR F c p)
theorem rowD_norm (F:ResidualFrame L B)(c:Vec (n-B.h))(a:ℝ)(ha:0≤a)(p:Point n):
    ‖rowD F c a p‖=max (a*‖rowH (B:=B) p‖) ‖rowR F c p‖:=by
  simp only [rowD,packRows_norm,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
theorem rowD_graph (F:ResidualFrame L B)(c:Vec (n-B.h))(ct:Torus c)(a:ℝ)(ap:0<a)(p:Point n)(tp:Torus p.2):
    rowD F c a p=0 ↔p=graph p.1:=by
  constructor
  · intro zero
    have h0:=congrArg norm zero;rw [rowD_norm _ _ _ ap.le,norm_zero] at h0
    have hu:monMap B.L p.2=hVal (B:=B) p.1:=by
      have hh:a*‖rowH (B:=B) p‖≤0:=(le_max_left ..).trans h0.le
      apply sub_eq_zero.mp;apply norm_le_zero_iff.mp
      change ‖rowH (B:=B) p‖≤0;nlinarith
    have hv:monMap F.S p.2=expo (addMap F.S p.1):=by
      have r0:rowR F c p=0:=norm_le_zero_iff.mp ((le_max_right ..).trans h0.le)
      funext j;exact sub_eq_zero.mp ((mul_eq_zero.mp (congrFun r0 j)).resolve_left (ct j))
    have mm (H:Rows B.h n):monMap H (expo p.1)=expo (addMap H p.1):=funext (fun i=>chi_expo _ _)
    have ss:monMap F.S (expo p.1)=expo (addMap F.S p.1):=funext (fun i=>chi_expo _ _)
    have recover (y:Vec n)(ty:Torus y):monMap B.baseLift (monMap B.L y)*monMap F.R (monMap F.S y)=y:=by
      rw [←mon_comp _ _ ty,←mon_comp _ _ ty,←mon_plus _ _ ty,F.blocks.2.1,mon_one]
    refine Prod.ext ?_ ?_
    · rfl
    calc p.2= _ :=(recover _ tp).symm
         _=expo p.1:=by rw [hu,hv,←ss,show hVal (B:=B) p.1=monMap B.L (expo p.1) from (mm _).symm,recover _ (expo_torus _)]
  · intro hit
    have e:=congrArg Prod.snd hit
    have hu:rowH (B:=B) p=0:=sub_eq_zero.mpr (by change monMap B.L p.2=_;rw [e];exact funext (fun i=>chi_expo _ _))
    have hv:rowR F c p=0:=by unfold rowR;rw [e,show monMap F.S (graph p.1).2=expo (addMap F.S p.1) from funext (fun i=>chi_expo _ _),sub_self,mul_zero]
    apply norm_eq_zero.mp;rw [rowD_norm _ _ _ ap.le,hu,hv,norm_zero,norm_zero,mul_zero,max_self]
end EAC.ResultI.Phase15
end

