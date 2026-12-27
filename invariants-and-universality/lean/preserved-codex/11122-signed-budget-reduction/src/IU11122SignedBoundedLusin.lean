import IU11122SignedTailMass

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

theorem bounded_closed_lusin (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (rc : Rays V S c) (law : SignedRayLaw V S c η) (mf : Meas V.toSets S c S c f)
    (hm : 0 < M) :
    ∃ h T, V.mem h c ∧ OpenOnLine V S h ∧ Small V η h M.val ∧
      V.mem T c ∧ Diff V.toSets S h T ∧ LineContinuousOn V S f T ∧
      ∀ y, V.mem y T → SignedBox V (M+M) y := by
  obtain ⟨u,mu,ou,su,off⟩ := lusin_exception hs rc law mf (double_pos hm)
  obtain ⟨v,mv,ov,sv,box⟩ := open_tails hs rc law (double_pos hm)
  obtain ⟨h,mh,un⟩ := prefix_event_pair rc.1 mu mv
  obtain ⟨T,dif⟩ := difference V.laws S h
  refine ⟨h,T,mh,open_line_pair ou ov un,small_cup law.1 mu mv un hm su sv,
    rc.1.2.2.1 _ _ _ rc.1.2.1 mh dif,dif,continuous_off_rays mf.1 dif ?_,?_⟩
  · intro q sq
    obtain ⟨a,b,oa,ob,rule⟩ := off q sq
    exact ⟨a,b,oa,ob,fun x y xy no => rule x y xy (fun m => no ((un x).mpr (.inl m)))⟩
  intro y ty
  obtain ⟨sy,no⟩ := (dif _).mp ty
  exact (box _ sy).mp (fun hit => no ((un _).mpr (.inr hit)))

/-- An internal reciprocal strictly below the cost of every measurable
enclosure. These are enclosures in this probability, not length prices. -/
theorem positive_hull_threshold (pr : Probability V.toSets S c η) (sub : V.sub Z S)
    (pos : NoNullHull V c η Z) :
    ∃ m : N V, 0 < m ∧ ∀ u, V.mem u c → V.sub Z u → V.mem (frac 1 m) (V.app η u) := by
  by_contra fail
  obtain ⟨g,mg,encl,bd⟩ := reciprocal_enclosures pr sub (by
    intro m hm
    by_contra no
    exact fail ⟨m,hm,fun u mu su => Classical.byContradiction fun n => no ⟨u,mu,su,n⟩⟩)
  obtain ⟨u,mu,rd⟩ := cover_intersection pr.1 mg
  refine pos ⟨u,mu,?_,fun z h => (rd _).mpr ⟨sub z h,fun n mn => encl _ mn _ h⟩⟩
  by_contra ne
  obtain ⟨m,hm,mem⟩ := (nonempty_reciprocal_iff (pr.2.2.1 _ mu)).mp ne
  exact bd m hm (measure_mono pr mu (mg.2 _ m.num).1
    (fun z mz => ((rd _).mp mz).2 _ m.num) _ mem)

/-- A bounded closed continuity piece retaining a length-positive part
of an arbitrary set with no measurable probability-null hull. -/
theorem signed_bounded_lusin (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (rc : Rays V S c) (law : SignedRayLaw V S c η)
    (mf : Meas V.toSets S c S c f) (sub : V.sub Z S) (pos : NoNullHull V c η Z) :
    ∃ m : N V, 0 < m ∧ ∃ h T a, V.mem h c ∧ OpenOnLine V S h ∧ Small V η h m.val ∧
      V.mem T c ∧ Diff V.toSets S h T ∧ LineContinuousOn V S f T ∧
      (∀ y, V.mem y T → SignedBox V (m+m) y) ∧ Intersection V.toSets Z T a ∧
      NoNullHull V c η a ∧ ¬ LebesgueLengthNull V a := by
  obtain ⟨m,hm,low⟩ := positive_hull_threshold law.1 sub pos
  obtain ⟨h,T,mh,oh,sm,mT,dif,cont,box⟩ := bounded_closed_lusin hs rc law mf hm
  obtain ⟨a,cap⟩ := intersection V.laws Z T
  have sa : V.sub a S := fun z mz => sub z ((cap _).mp mz).1
  have keep : NoNullHull V c η a := by
    rintro ⟨U,mU,zU,sU⟩
    obtain ⟨u,mu,un⟩ := prefix_event_pair rc.1 mh mU
    have zu : V.sub Z u := fun z mz => (un _).mpr
      (or_iff_not_imp_left.mpr fun no => sU _ ((cap _).mpr ⟨mz,(dif _).mpr ⟨sub _ mz,no⟩⟩))
    exact sm (measure_le_off_patch law.1 mu mh mU zU
      (fun z _ no mem => ((un z).mp mem).resolve_right no) _ (low _ mu zu))
  exact ⟨m,hm,h,T,a,mh,oh,sm,mT,dif,cont,box,cap,keep,
    length_positive_of_no_null_hull hs rc law sa keep⟩

end
end IU11122
