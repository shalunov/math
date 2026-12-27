import CrossStep
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

variable {P L T D Q R a p q x y b t u : M.obj} {G : Set M.obj}

structure Stage (M : ZFCModel.{0}) (P L T D Q R a : M.obj) : Prop where
  it : Iteration M P L T D
  here : M.mem a M.omegaTwo
  next : M.mem (M.succ a) M.omegaTwo
  left : Cut M P a Q
  right : Cut M P (M.succ a) R
  persistent : Persist M Q L D a

namespace Stage
variable (s : Stage M P L T D Q R a) (g : Generic (internalOrder s.it.orderOn) G)

include g in
theorem before : Generic (internalOrder (cut_order s.it.orderOn s.left)) (segment M G Q) :=
  segment_generic s.it s.here s.left g

include g in
theorem after : Generic (internalOrder (cut_order s.it.orderOn s.right)) (segment M G R) :=
  segment_generic s.it s.next s.right g

noncomputable def site := graph (cut_order s.it.orderOn s.left)
noncomputable abbrev world := extension s.site (s.before g)

include s g
theorem before_meets : Meets M Q L (segment M G Q) := (meeting_iff _).mp (s.before g)
theorem after_meets : Meets M R L (segment M G R) := (meeting_iff _).mp (s.after g)

theorem restrict_mem (h : p ∈ segment M G R) (r : Prefix M p a x) : x ∈ segment M G Q :=
  at_prefix s.it ((meeting_iff _).mp g) s.here s.left h.1 r

theorem extend_at {v u : M.obj} (lz : linked M D a (segment M G Q) v u)
    (hx : x ∈ segment M G Q) :
    ∃ y ∈ segment M G Q, M.atPair L y x ∧
      (v = u ∨ M.atPair D y (M.ordered a (M.ordered v u))) := by
  rcases lz with e|⟨z,hz,t⟩
  · exact ⟨_,hx,(cut_order s.it.orderOn s.left).refl _ hx.2,.inl e⟩
  obtain ⟨y,hy,b,d⟩ := (s.before_meets g).directed _ _ hx hz
  exact ⟨_,hy,b,.inr (s.persistent _ _ _ _ hz.2 hy.2 d t)⟩

theorem insert_at {v : M.obj} (hx : x ∈ segment M G Q) (l : permitted M T a (segment M G Q) v) :
    ∃ y ∈ segment M G Q, M.atPair L y x ∧ M.atPair T y (M.ordered a v) := by
  obtain ⟨z,hz,t⟩ := l
  obtain ⟨y,hy,b,d⟩ := (s.before_meets g).directed _ _ hx hz
  exact ⟨_,hy,b,strengthen_t s.it s.here s.left hz.2 hy.2 d t⟩

theorem slot (hp : p ∈ segment M G R) (b : M.atPair p a t) :
    permitted M T a (segment M G Q) t :=
  last_allowed s.it s.here s.left ((meeting_iff _).mp g) hp.1 b

theorem reverse_at (hp : p ∈ segment M G R) (hq : q ∈ segment M G R)
    (l : M.atPair L q p) (b : M.atPair p a t) :
    ∃ v, M.atPair q a v ∧ linked M D a (segment M G Q) v t := by
  obtain ⟨v,f,h⟩ := ((s.it.order _ _ ((s.right _).mp hq.2).1 ((s.right _).mp hp.2).1).mp l)
    _ _ b
  refine ⟨v,f,h.imp id ?_⟩
  rintro ⟨x,k,d⟩
  exact ⟨x,s.restrict_mem g hq k,d⟩
end Stage

end IU13B2.Dyadic.Cross
