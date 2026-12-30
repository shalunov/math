import SharpActualEMCrossAtoms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ k v σ L Y i j l K O C E S W Q D F T Z O' C' E' S'
  n s t a b u : V.obj} {H : V.obj → Prop}

/-- The intermediate assignment keeps the entire cut fixed and reads
the same internal tuple index on either side of the split. -/
theorem sharp_actual_em_cross_assign
    (q : SharpEMRealizationTest V A γ k v σ L Y H) (iy : V.mem i Y)
    (f : sharpEMCutFrame V A i K O C E S) (nw : V.mem n V.omega)
    (ls : sharpEMFrameLater V W (fun x => V.mem x Y) i n s)
    (lu : sharpEMFrameLater V W (fun x => V.mem x Y) i n u)
    (ab : sharpEMCrossPair V W K n s t a b) :
    ∃ r, sharpEMCrossPair V W K n s u a r ∧ sharpEMCrossPair V W K n u t r b := by
  have slot (h) (hw : V.mem h V.omega) :
      ∃ y, V.mem y W ∧ sharpEMCrossVaries V K n s u (V.app a h) y ∧
        sharpEMCrossVaries V K n u t y (V.app b h) := by
    rcases ab.2.2 h hw with fixed|⟨m,mn,ma,mb⟩
    · exact ⟨_,(ab.1.2 _ hw).1,.inl ⟨rfl,fixed.2⟩,.inl fixed⟩
    · exact ⟨_,(lu.1.2 _ mn).1,.inr ⟨m,mn,ma,rfl⟩,.inr ⟨m,mn,rfl,mb⟩⟩
  obtain ⟨r,graph⟩ := V.relate V.omega W (push a (push K (push n (push s (V.env u)))))
    (fun w => ∃ x, V.atPair (w 2) (w 0) x ∧ ((x = w 1 ∧ V.mem x (w 3)) ∨
      ∃ m, V.mem m (w 4) ∧ V.atPair (w 5) m x ∧ V.atPair (w 6) m (w 1))) (by int16410)
  have test : V.Rel V.omega W r (fun h y => sharpEMCrossVaries V K n s u (V.app a h) y) := by
    refine ⟨graph.1,fun h y hw yw => (graph.2 _ _ hw yw).trans ?_⟩
    change (∃ x, V.atPair a h x ∧ ((x = y ∧ V.mem x K) ∨
      ∃ m, V.mem m n ∧ V.atPair s m x ∧ V.atPair u m y)) ↔ _
    constructor
    · rintro ⟨x,hx,move⟩
      rw [map_at ab.1 hx]
      rcases move with fixed|⟨m,mn,mx,my⟩
      · exact .inl fixed
      · exact .inr ⟨m,mn,map_at ls.1 mx,map_at lu.1 my⟩
    · intro move
      refine ⟨_,(ab.1.2 _ hw).2,?_⟩
      rcases move with fixed|⟨m,mn,mx,my⟩
      · exact .inl fixed
      · exact .inr ⟨m,mn,mx ▸ (ls.1.2 _ mn).2,my ▸ (lu.1.2 _ mn).2⟩
  obtain ⟨rm,ar⟩ := test.map (fun h hw => by
    obtain ⟨y,yw,ay,_⟩ := slot _ hw
    exact ⟨y,yw,ay,fun _ _ az =>
      (sharp_actual_em_cross_slot_pair q iy f nw ls lu az ay).1.mp rfl⟩)
  refine ⟨r,⟨ab.1,rm,ar⟩,rm,ab.2.1,?_⟩
  intro h hw
  obtain ⟨y,_,ay,yb⟩ := slot _ hw
  have eq := (sharp_actual_em_cross_slot_pair q iy f nw ls lu ay (ar _ hw)).1.mp rfl
  exact eq ▸ yb

theorem sharp_actual_em_cross_slide
    (q : SharpEMRealizationTest V A γ k v σ L Y H) (cut : sharpEMCutFrame V A v W Q D F T)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A l Z O' C' E' S')
    (front : SharpEMFront V Y W i j n s t) (ab : sharpEMCrossPair V W K n s t a b)
    (ly : V.mem l Y) (il : V.mem i l) (lj : V.mem l j) :
    ∃ u r, SharpEMFront V Y W l j n s u ∧ SharpEMFront V Y W i l n u t ∧
      sharpEMCrossPair V W Z n s u a r ∧ sharpEMCrossPair V W K n u t r b := by
  obtain ⟨u,lu,ul,rest,later,upper⟩ := sharp_actual_em_first (fun _ xy => (q.ord xy).1)
    front.base front.len front.upper front.lower front.zero front.lo front.rest ly
    (q.low_sub cut _ ly) il (front.hi.symm ▸ lj)
  obtain ⟨r,ar,rb⟩ := sharp_actual_em_cross_assign q front.base f front.len front.upper lu ab
  have small : SharpEMFront V Y W i l n u t :=
    ⟨front.base,front.len,front.zero,lu,front.lower,ul,front.lo,il,rest⟩
  have big : SharpEMFront V Y W l j n s u :=
    ⟨ly,front.len,front.zero,upper,later,front.hi,ul,lj,
      fun h hn ne => (front.rest h hn ne).trans (rest h hn ne).symm⟩
  refine ⟨u,r,big,small,⟨ar.1,ar.2.1,?_⟩,rb⟩
  intro h hw
  rcases ar.2.2 h hw with ⟨e,fixed⟩|move
  · exact .inl ⟨e,sharp_actual_em_cut_sub f g il _ fixed⟩
  · exact .inr move

end IU13B2.Dyadic.InternalTree.Loom
