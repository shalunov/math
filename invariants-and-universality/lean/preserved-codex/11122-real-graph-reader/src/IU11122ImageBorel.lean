import IU11122CantorBorel

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

def CanMeet (V : ZFCModel.{0}) (U F p q : V.obj) :=
  ∃ c w, V.mem c U ∧ V.atPair F c w ∧ V.mem p w ∧ ¬ V.mem q w

theorem dCanMeet (V : ZFCModel.{0}) (U F p q : Nat) :
    V.D (fun z => CanMeet V (z U) (z F) (z p) (z q)) := by
  unfold CanMeet
  int16410

theorem obs_above (rb : Rays V I b) (q : V.obj) :
    Observed V I b (fun z => Above4 V z q) := by
  obtain ⟨Q,f,hq,mf,of'⟩ := ratio_codes V
  let rel : GroundRelation V := fun t r z => ¬ V.mem r z ∧ RatLT V.toSets r (t 0)
  have dr : InternallyCodedRelation V rel := fun idx i z =>
    (D.neg (D.atom V i z)).both (dLt V i (idx 0))
  have en : Enumerated V Q := ⟨f,mf,of'⟩
  refine obs_and rb.1 (obs_const rb.1 _) (obs_congr (obs_some rb.1 en dr (V.env q)
    (fun r _ => obs_and rb.1 (obs_not rb.1 (obs_ray rb r)) (obs_const rb.1 _))) ?_)
  exact fun _ _ => exists_congr fun r => and_congr (hq r) Iff.rfl

theorem obs_closure (int : Interval V.toSets I) (rb : Rays V I b) (U F : V.obj) :
    Observed V I b (fun z => ClosePrefix V U F z V.empty V.empty) := by
  obtain ⟨Q,f,hq,mf,of'⟩ := ratio_codes V
  have en : Enumerated V Q := ⟨f,mf,of'⟩
  let rel : GroundRelation V := fun t p z => ∀ q, V.mem q (t 0) →
    ¬ V.mem p z ∨ ¬ Above4 V z q ∨ CanMeet V (t 1) (t 2) p q
  have dr : InternallyCodedRelation V rel := by
    intro idx p z
    unfold rel
    repeat' first | apply dCanMeet | apply dAbove4 | apply D.atom | apply D.neg |
      apply D.either | apply D.imp | apply D.every
  refine obs_congr (obs_all rb.1 en dr (push Q (push U (V.env F))) ?_) ?_
  · intro p _
    let test : GroundRelation V := fun t q z =>
      ¬ V.mem (t 0) z ∨ ¬ Above4 V z q ∨ CanMeet V (t 1) (t 2) (t 0) q
    have dt : InternallyCodedRelation V test := by
      intro idx q z
      unfold test
      repeat' first | apply dCanMeet | apply dAbove4 | apply D.atom | apply D.neg | apply D.either
    exact obs_all rb.1 en dt (push p (push U (V.env F))) (fun q _ =>
      obs_or rb.1 (obs_not rb.1 (obs_ray rb p)) (obs_or rb.1 (obs_not rb.1 (obs_above rb q))
        (obs_const rb.1 (CanMeet V U F p q))))
  intro z mz
  constructor
  · intro h p q mp aq
    have a := h p ((hq p).mpr (normal_mem (normalized_interval int mz) mp).1)
      q ((hq q).mpr aq.1)
    obtain ⟨c,w,m,e,t⟩ := (a.resolve_left (fun t => t mp)).resolve_left (fun t => t aq)
    exact ⟨c,w,m,fun _ hn => (V.laws.empty_spec _ hn).elim,e,t⟩
  intro h p _ q _
  by_cases mp : V.mem p z
  · by_cases aq : Above4 V z q
    · obtain ⟨c,w,m,_,e,t⟩ := h p q mp aq
      exact .inr (.inr ⟨c,w,m,e,t⟩)
    exact .inr (.inl aq)
  exact .inl mp

theorem obs_closed_image (ch : CantorChart V d I F) (rb : Rays V I b)
    (cu : PrefixClosed V U) :
    Observed V I b (fun z => ∃ v, V.mem v U ∧ V.app F v = z) :=
  obs_congr (obs_closure ch.2.1 rb U F)
    (fun _ m => chart_closed ch cu (normalized_interval ch.2.1 m))

theorem compose_internal (mf : V.Map f X Y) (mg : V.Map g Y Z) :
    ∃ h, V.Map h X Z ∧ ∀ i, V.mem i X → V.app h i = V.app g (V.app f i) := by
  obtain ⟨r,hr⟩ := V.relate X Z (push f (V.env g))
    (fun t => ∃ y, V.atPair (t 2) (t 0) y ∧ V.atPair (t 3) y (t 1)) (by int16410)
  obtain ⟨h,mh,sel⟩ := select hr (by
    intro i mi
    have m := mf.2 i mi
    exact ⟨_,(mg.2 _ m.1).1,_,m.2,(mg.2 _ m.1).2⟩)
  refine ⟨h,mh,?_⟩
  intro i mi
  obtain ⟨a,e,t⟩ := sel i mi
  change V.atPair f i a at e
  rw [map_at mf e]
  exact (map_at mg t).symm

end
end IU11122
