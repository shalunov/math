import IU11122LusinRayTests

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

theorem lusin_exception (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (rc : Rays V S c) (law : SignedRayLaw V S c η) (mf : Meas V.toSets S c S c f)
    (hm : 0 < M) :
    ∃ h, V.mem h c ∧ OpenOnLine V S h ∧ Small V η h M.val ∧
      ∀ q, SignedQ V q → RayOff V S f q h := by
  obtain ⟨Q,hq,e,me,onto⟩ := signed_enumeration V
  obtain ⟨d,dy⟩ := make_dyadic V
  obtain ⟨g,mg,rows⟩ := lusin_roster hs rc law mf me dy M
  obtain ⟨h,mh,un⟩ := union_event rc.1 mg
  have split (n) (mn : V.mem n V.omega) :
      (V.mem n M.val ∧ V.app g n = V.empty) ∨
      ∃ i : N V, n = (M+i).val ∧ Small V η (V.app g n) (V.app d (V.succ n)) ∧
        OpenOnLine V S (V.app g n) ∧ RayOff V S f (V.app e i.val) (V.app g n) := by
    rcases rows _ mn with init|⟨i,q,k,mi,ad,eq,dk,sm,op,off⟩
    · exact .inl init
    let j : N V := ⟨i,mi⟩
    rw [← map_at me eq] at off
    rw [← map_at dy.map dk] at sm
    exact .inr ⟨j,(add_iff (A := M) (B := j)).mp ad,
      (guarded_small_iff law.1 (mg.2 _ mn).1).mp sm,op,off⟩
  have le (i : N V) : M ≤ M+i := le_add_of_nonneg_right (N.nonneg _)
  have bd : Budgeted V η d g := by
    intro n mn
    rcases split _ mn with ⟨_,eq⟩|⟨_,_,sm,_⟩
    · rw [eq]; exact empty_line_small law.1 _
    exact sm
  have ini (n) (lt : V.mem n M.val) : V.app g n = V.empty := by
    rcases split n (V.omega_ord.1 _ M.num _ lt) with ⟨_,eq⟩|⟨i,rfl,_⟩
    · exact eq
    exact ((le i).not_gt (N.lt.mpr lt)).elim
  refine ⟨h,mh,open_line_seq un ?_,budgeted_event_union law.1 mg dy bd hm ini un,?_⟩
  · intro n mn
    rcases split _ mn with ⟨_,eq⟩|⟨_,_,_,op,_⟩
    · rw [eq]; exact open_line_empty _ _
    exact op
  intro q sq
  obtain ⟨n,mn,rfl⟩ := onto _ ((hq _).mpr sq)
  let i : N V := ⟨n,mn⟩
  rcases split _ (M+i).num with ⟨lt,_⟩|⟨j,eq,_,_,u,v,ou,ov,hit⟩
  · exact ((le i).not_gt (N.lt.mpr lt)).elim
  have ji : j=i := (add_left_cancel (show M+i=M+j from N.ext eq)).symm
  subst j
  exact ⟨u,v,ou,ov,fun x y xy no => hit _ _ xy
    (fun z => no ((un x).mpr ⟨_,(M+i).num,z⟩))⟩

/-- Restriction of the original total graph to the subspace T, with
the same rational basis and both subbasic rays as LineContinuous. -/
def LineContinuousOn (V : ZFCModel.{0}) (S f T : V.obj) :=
  V.Map f S S ∧ V.sub T S ∧ ∀ q, SignedQ V q →
    LineOpen V T (fun x => V.mem q (V.app f x)) ∧
    LineOpen V T (fun x => ∃ r, LessQ V r q ∧ ¬ V.mem r (V.app f x))

theorem continuous_off_rays (mf : V.Map f S S)
    (dif : Diff V.toSets S h T)
    (off : ∀ q, SignedQ V q → RayOff V S f q h) :
    LineContinuousOn V S f T := by
  have atx (x) (mx : V.mem x T) := (mf.2 x ((dif x).mp mx).1).2
  refine ⟨mf,fun x m => ((dif _).mp m).1,fun q sq => ⟨?_,?_⟩⟩
  · intro x mx hit
    obtain ⟨u,v,ou,_,rule⟩ := off _ sq
    obtain ⟨sx,no⟩ := (dif _).mp mx
    obtain ⟨l,r,lt,t,all⟩ := ou _ sx ((rule _ _ (atx _ mx) no).1.mp hit)
    exact ⟨l,r,lt,t,fun y my e => (rule _ _ (atx _ my) ((dif _).mp my).2).1.mpr
      (all y ((dif _).mp my).1 e)⟩
  rintro x mx ⟨s,lt,miss⟩
  obtain ⟨u,v,_,ov,rule⟩ := off _ (lessQ_iff.mp lt).1
  obtain ⟨sx,no⟩ := (dif _).mp mx
  obtain ⟨l,r,o,t,all⟩ := ov _ sx ((rule _ _ (atx _ mx) no).2.mp miss)
  exact ⟨l,r,o,t,fun y my e => ⟨s,lt,(rule _ _ (atx _ my) ((dif _).mp my).2).2.mpr
    (all y ((dif _).mp my).1 e)⟩⟩

/-- Lusin with a closed good set, for the signed probability. -/
theorem signed_closed_lusin (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (rc : Rays V S c) (law : SignedRayLaw V S c η) (mf : Meas V.toSets S c S c f)
    (hm : 0 < M) :
    ∃ h T, V.mem h c ∧ OpenOnLine V S h ∧ Small V η h M.val ∧
      V.mem T c ∧ Diff V.toSets S h T ∧ LineContinuousOn V S f T := by
  obtain ⟨h,mh,oh,sm,off⟩ := lusin_exception hs rc law mf hm
  obtain ⟨T,dif⟩ := difference V.laws S h
  exact ⟨h,T,mh,oh,sm,rc.1.2.2.1 _ _ _ rc.1.2.1 mh dif,dif,
    continuous_off_rays mf.1 dif off⟩

end
end IU11122
