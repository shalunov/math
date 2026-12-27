import IU11122LusinClosedSet

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}

/-- An arbitrary internal E without a measurable null hull retains
this property on some closed set of continuity. No measurability of
E, or of E intersected with the closed set, is needed. -/
theorem lusin_positive_piece (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (rc : Rays V S c) (law : SignedRayLaw V S c η)
    (mf : Meas V.toSets S c S c f) (sub : V.sub Z S) (pos : NoNullHull V c η Z) :
    ∃ h T a, V.mem h c ∧ OpenOnLine V S h ∧ V.mem T c ∧ Diff V.toSets S h T ∧
      LineContinuousOn V S f T ∧ Intersection V.toSets Z T a ∧
      NoNullHull V c η a ∧ ¬ LebesgueLengthNull V a := by
  by_contra fail
  have small (m : N V) (hm : 0 < m) :
      ∃ u, V.mem u c ∧ V.sub Z u ∧ ¬ V.mem (frac 1 m) (V.app η u) := by
    obtain ⟨h,T,mh,oh,sm,mT,dif,cont⟩ := signed_closed_lusin hs rc law mf hm
    obtain ⟨a,cap⟩ := intersection V.laws Z T
    have hull : ∃ U, V.mem U c ∧ V.app η U = V.empty ∧ V.sub a U := by
      by_contra no
      have sa : V.sub a S := fun z mz => sub z ((cap z).mp mz).1
      exact fail ⟨h,T,a,mh,oh,mT,dif,cont,cap,no,
        length_positive_of_no_null_hull hs rc law sa no⟩
    obtain ⟨U,mU,zU,sU⟩ := hull
    obtain ⟨u,mu,un⟩ := prefix_event_pair rc.1 mh mU
    refine ⟨u,mu,?_,fun hit => sm (measure_le_off_patch law.1 mu mh mU zU
      (fun z _ no mem => ((un z).mp mem).resolve_right no) _ hit)⟩
    intro z mz
    apply (un _).mpr
    exact or_iff_not_imp_left.mpr (fun no =>
      sU z ((cap _).mpr ⟨mz,(dif _).mpr ⟨sub z mz,no⟩⟩))
  obtain ⟨g,mg,encl,bd⟩ := reciprocal_enclosures law.1 sub small
  obtain ⟨u,mu,rd⟩ := cover_intersection law.1.1 mg
  refine pos ⟨u,mu,?_,fun z h => (rd _).mpr ⟨sub z h,fun n mn => encl _ mn _ h⟩⟩
  by_contra ne
  obtain ⟨m,hm,mem⟩ := (nonempty_reciprocal_iff (law.1.2.2.1 _ mu)).mp ne
  exact bd m hm (measure_mono law.1 mu (mg.2 _ m.num).1
    (fun z mz => ((rd _).mp mz).2 _ m.num) _ mem)

end
end IU11122
