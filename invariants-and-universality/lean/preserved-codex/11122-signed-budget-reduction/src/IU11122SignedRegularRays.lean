import IU11122SignedRegularUnions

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

theorem regular_sigma (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (pr : Probability V.toSets S c η)
    (read : ∀ a, V.mem a R ↔ LineRegular V S c η a) :
    Sigma V.toSets S R := by
  refine ⟨fun a h => pr.1.1 _ ((read _).mp h).1,?_,?_,?_⟩
  · apply (read _).mpr
    exact regular_complement pr (regular_empty hs pr)
      (fun t => (and_iff_left (V.laws.empty_spec t)).symm)
  · intro a b e ma mb dif
    have ra := (read _).mp ma
    have rb := (read _).mp mb
    obtain ⟨t,dt⟩ := difference V.laws S a
    have rt := regular_complement pr ra dt
    obtain ⟨w,_,uw⟩ := prefix_event_pair pr.1 rt.1 rb.1
    apply (read _).mpr
    apply regular_complement pr (regular_cup hs pr rt rb uw)
    intro z
    rw [dif,uw,dt]
    have sub : V.mem z a → V.mem z S := (V.laws.power_spec _ _).mp (pr.1.1 _ ra.1) _
    tauto
  intro f a mf un
  have regs := fun n mn => (read _).mp (mf.2 n mn).1
  have m : V.Map f V.omega c := ⟨mf.1,fun n mn => ⟨(regs n mn).1,(mf.2 _ mn).2⟩⟩
  exact (read _).mpr (regular_countable_cup hs pr m un regs)

theorem strict_upper_event (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (rc : Rays V S c) (r : V.obj) :
    ∃ e, V.mem e c ∧ OpenOnLine V S e ∧
      ∀ y, V.mem y e ↔ V.mem y S ∧ ∃ q, LessQ V q r ∧ ¬ V.mem q y := by
  obtain ⟨Q,hq,en⟩ := signed_enumeration V
  let rel : GroundRelation V := fun z s y => LessQ V s (z 0) ∧ ¬ V.mem s y
  have dr : InternallyCodedRelation V rel := fun idx s y =>
    (dLessQ V s (idx 0)).both (D.neg (D.atom V s y))
  have obs : Observed V S c (fun y => ∃ q, LessQ V q r ∧ ¬ V.mem q y) := by
    refine obs_congr (obs_some rc.1 en dr (V.env r)
      (fun s _ => obs_and rc.1 (obs_const rc.1 _) (obs_not rc.1 (obs_ray rc s)))) ?_
    exact fun _ _ => exists_congr fun s =>
      and_iff_right_of_imp (fun h => (hq s).mpr (lessQ_iff.mp h.1).1)
  obtain ⟨e,me,read⟩ := realize_observed rc.1 obs
  refine ⟨e,me,?_,read⟩
  intro x sx mx
  have cut := (hs _).mp sx
  obtain ⟨l,ml⟩ := cut.1
  have hit : OpenTest V l r x := ⟨ml,((read _).mp mx).2⟩
  exact ⟨l,r,ordered_window cut hit,hit,fun _ sy h => (read _).mpr ⟨sy,h.2⟩⟩

theorem small_right_interval (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (law : SignedRayLaw V S c η) (sq : SignedQ V q) (hm : 0 < M) :
    ∃ r w, LessQ V q r ∧ V.mem w c ∧ Small V η w M.val ∧
      ∀ y, V.mem y w ↔ V.mem y S ∧ V.mem q y ∧ ¬ V.mem r y := by
  obtain ⟨a,b,_,hb,ab,rise,_⟩ := law.2 _ sq
  have hd := times_pos hb (next_pos M)
  have gap' : a*(M+1)+1 < b*(M+1) := by
    calc
      _ < a*(M+1)+(M+1) := plus_strict (by rw [add_comm M]; exact plus_incr 1 hm) _
      _ = (a+1)*(M+1) := by ring
      _ ≤ b*(M+1) := mul_le_mul_of_nonneg_right (step_le.mpr ab) (next_pos M).le
  obtain ⟨r,br⟩ := inverse_ratio ((inside_frac hd).mpr ⟨next_pos _,gap'⟩)
  have eq : a*(b*(M+1))+b = (a*(M+1)+1)*b := by ring
  obtain ⟨w,mw,read,wt⟩ := signed_half_open_weight hs law rise.bridge br hb hd eq
  refine ⟨r,w,lessQ_iff.mpr ⟨sq,br.valid.1,(bridge_order rise.bridge br).mpr
    ((frac_lt hb hd).mpr ((plus_incr _ hb).trans_eq eq))⟩,mw,?_,read⟩
  intro bad
  have lt := (frac_lt (A := 1) (C := b) hm (times_pos hb hd)).mp ((wt _).mp bad).2
  rw [one_mul] at lt
  have top := mul_le_mul_of_nonneg_right (ge_one hb) (next_pos M).le
  rw [one_mul] at top
  exact lt.not_ge (mul_le_mul_of_nonneg_left ((plus_incr M N.one_pos).le.trans top) hb.le)

theorem regular_signed_ray (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (rc : Rays V S c) (law : SignedRayLaw V S c η)
    (ray : SignedRay V S a) : LineRegular V S c η a := by
  have ma := rc.2.1 _ ray
  obtain ⟨q,rule⟩ := ray
  by_cases sq : SignedQ V q
  · have op : OpenOnLine V S a := by
      intro x sx mx
      have cut := (hs _).mp sx
      obtain ⟨r,t⟩ := upper_test_exists cut
      have hit : OpenTest V q r x := ⟨((rule _).mp mx).2,t⟩
      exact ⟨q,r,ordered_window cut hit,hit,fun y sy h => (rule _).mpr ⟨sy,h.1⟩⟩
    refine ⟨ma,fun m hm => ?_⟩
    obtain ⟨r,w,lt,mw,sm,rd⟩ := small_right_interval hs law sq hm
    obtain ⟨v,mv,ov,uv⟩ := strict_upper_event hs rc r
    refine ⟨a,v,w,ma,op,mv,ov,mw,sm,fun _ h => h,?_,?_⟩
    · exact fun z sz no => (uv _).mpr ⟨sz,q,lt,fun h => no ((rule _).mpr ⟨sz,h⟩)⟩
    intro z za zv
    obtain ⟨sz,mem⟩ := (rule _).mp za
    obtain ⟨s,sr,no⟩ := ((uv _).mp zv).2
    obtain ⟨ss,_,ord⟩ := lessQ_iff.mp sr
    exact (rd _).mpr ⟨sz,mem,fun h => no (((hs _).mp sz).2.2.2 _ _ ss h ord)⟩
  have eq : a = V.empty := empty_bound (V := V) (by
    intro x mx
    obtain ⟨sx,hx⟩ := (rule _).mp mx
    exact (sq ((((hs _).mp sx).2.2.1 _ hx).1)).elim)
  rw [eq]
  exact regular_empty hs law.1

end
end IU11122
