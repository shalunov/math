import SharpActualEMGuardedCode
import SharpActualEMRepoint
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {d : V.obj}

/-- The bound depends on the original body alone. Adding a guard
beyond that bound compares all earlier ordinals of the two word
points in their own realizing structures. -/
theorem sharp_actual_em_guard_transfer (G : SharpEMDecoder V) (dc : V.mem d G.C) :
    ∃ n, V.mem n V.omega ∧ ∀ A γ σ τ L M i j u v U W O C E S Q D F T a,
      sharpEMRealizingLevel V A γ σ τ L M i u U →
      sharpEMRealizingLevel V A γ σ τ L M j v W →
      sharpEMCutFrame V A u U O C E S → sharpEMCutFrame V A v W Q D F T →
      V.Map a V.omega U → V.Map a V.omega W → sharpEMFixedPart V A γ a n →
      ((∀ y, V.mem y i → sharpEMInst V U S d a y) ↔
        ∀ y, V.mem y j → sharpEMInst V W T d a y) ∧
      ∀ y, (y = A ∨ V.mem y (V.succ γ)) →
        (sharpEMInst V U S d a y ↔ sharpEMInst V W T d a y) := by
  obtain ⟨n,nw,pre⟩ := sharp_actual_em_instance_prefix G dc
  obtain ⟨r,rc,read⟩ := sharp_actual_em_guarded_code G dc nw
  refine ⟨n,nw,?_⟩
  intro A γ σ τ L M i j u v U W O C E S Q D F T a pi pj f g am bm fixed
  obtain ⟨b,b',bu,bw,pa,pb,bi,bj,lift⟩ := sharp_actual_em_repoint_pair pi pj f g am nw fixed
  have iu := pi.height
  have jw := pj.height
  have tr (t X R N Z Y) (cap : sharpEMCutFrame V A t X R N Z Y) : V.isTrans X := by
    obtain ⟨_,levels,last⟩ := sharp_actual_em_order_last cap.1.2
    exact (sharp_actual_em_history_stages cap.1.1 levels t
      ((V.mem_succ _ _).mpr (.inr rfl)) X last).1
  constructor
  · have eq := (read _ _ _ _ _ _ f.2 bu).symm.trans
      ((lift r ((sharp_actual_em_internal_frame_codes G f.2).symm ▸ rc)).trans
        (read _ _ _ _ _ _ g.2 bw))
    rw [bi _ nw (IU16410.not_self V _),bj _ nw (IU16410.not_self V _)] at eq
    have left (y) (yi : V.mem y i) := tr _ _ _ _ _ _ f i iu.2.2.1 y yi
    have right (y) (yj : V.mem y j) := tr _ _ _ _ _ _ g j jw.2.2.1 y yj
    have l := pre _ _ _ _ _ _ _ f.2 am bu pa
    have r' := pre _ _ _ _ _ _ _ g.2 bm bw pb
    exact ⟨fun h y yj => (r' _ (right _ yj)).mpr (eq.mp
      (fun x xu xi => (l _ xu).mp (h x xi)) y (right _ yj) yj),
      fun h y yi => (l _ (left _ yi)).mpr (eq.mpr
        (fun x xw xj => (r' _ xw).mp (h x xj)) y (left _ yi) yi)⟩
  intro y fy
  have yu := fy.elim (fun e => e.symm ▸ iu.2.2.2.1) (iu.2.2.2.2 _)
  have yw := fy.elim (fun e => e.symm ▸ jw.2.2.2.1) (jw.2.2.2.2 _)
  rw [pre _ _ _ _ _ _ _ f.2 am bu pa _ yu,pre _ _ _ _ _ _ _ g.2 bm bw pb _ yw]
  obtain ⟨s,sm,sb⟩ := sharp_assignment_push_exists yu bu
  obtain ⟨t,tm,tb⟩ := sharp_assignment_push_exists yw bw
  obtain ⟨_,_,_,_,_,_,_,_,p⟩ := pi
  obtain ⟨_,_,_,_,_,_,_,_,q⟩ := pj
  have e : V.atPair S d s ↔ V.atPair T d t := by
    apply sharp_actual_em_word_lift p q f g sm tm _ ((sharp_actual_em_internal_frame_codes G f.2).symm ▸ dc)
    intro h hw
    rcases V.pred h hw with rfl|⟨l,lw,rfl⟩
    · rw [map_at sm sb.1,map_at tm tb.1]
      exact .inl ⟨rfl,fy⟩
    rw [map_at sm (sb.2 _ _ _ lw rfl (bu.2 _ lw).2),map_at tm (tb.2 _ _ _ lw rfl (bw.2 _ lw).2)]
    by_cases ln : V.mem l n
    · rw [← pa _ ln,← pb _ ln]
      exact .inl ⟨rfl,fixed _ ln⟩
    exact .inr ⟨bi _ lw ln,bj _ lw ln⟩
  constructor
  · rintro ⟨w,wm,wb,yes⟩
    exact ⟨_,tm,tb,e.mp (sharp_assignment_push_unique bu wm sm wb sb ▸ yes)⟩
  rintro ⟨w,wm,wb,yes⟩
  exact ⟨_,sm,sb,e.mpr (sharp_assignment_push_unique bw wm tm wb tb ▸ yes)⟩
end IU13B2.Dyadic.InternalTree.Loom
