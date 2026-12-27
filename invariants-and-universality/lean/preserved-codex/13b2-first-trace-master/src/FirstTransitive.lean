import FirstSchedule
import IU13B2InternalTransfinite
/-! Only the existing Inclusion.zero and Inclusion.natural are needed from
the older bank terminal. No elementarity of the inclusion is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.FirstTrace
variable {V M : ZFCModel.{0}}


variable (e : Inclusion M V)

theorem lift_count {A : M.obj} (s : Count M A) : Count V (e.j A) := by
  obtain ⟨f,m,i⟩ := s
  have app (x) (h : M.mem x A) : V.app (e.j f) (e.j x) = e.j (M.app f x) := by
    apply V.laws.application _ _ _ ((e.graph _ _ _).mpr (m.2 x h).2)
    intro y b
    obtain ⟨t,u,l⟩ := (e.members _ _).mp b
    obtain ⟨z,_,rfl⟩ := m.1 _ u
    rw [e.ordered] at l
    obtain ⟨a,d⟩ := ordered_inj (M := V) l
    obtain rfl := e.inj _ _ a
    exact d.symm
  unfold Count
  rw [← e.natural]
  refine ⟨e.j f,⟨?_,?_⟩,?_⟩
  · intro t h
    obtain ⟨z,hz,rfl⟩ := (e.members _ _).mp h
    obtain ⟨x,hx,rfl⟩ := m.1 _ hz
    exact ⟨e.j x,(e.mem _ _).mpr hx,by rw [app x hx,e.ordered]⟩
  · intro x h
    obtain ⟨u,w,rfl⟩ := (e.members _ _).mp h
    rw [app _ w]
    exact ⟨(e.mem _ _).mpr (m.2 _ w).1,(e.graph _ _ _).mpr (m.2 _ w).2⟩
  · intro x y hx hy d
    obtain ⟨a,ha,rfl⟩ := (e.members _ _).mp hx
    obtain ⟨b,hb,rfl⟩ := (e.members _ _).mp hy
    rw [app _ ha,app _ hb] at d
    exact congrArg e.j (i _ _ ha hb (e.inj _ _ d))

theorem lift_real (x : M.obj) : V.mem (e.j x) (C V) ↔ M.mem x (C M) := by
  unfold C
  rw [V.laws.power_spec,M.laws.power_spec,← e.natural]
  exact transferSub e _ _

theorem lift_adjoin (x y : M.obj) :
    e.j (M.adjoin x y) = V.adjoin (e.j x) (e.j y) := by
  apply V.laws.ext
  intro t
  rw [e.members,V.adjoin_iff]
  constructor
  · rintro ⟨a,m,rfl⟩
    exact ((M.adjoin_iff _ _ _).mp m).imp (e.mem _ _).mpr (congrArg e.j)
  · rintro (m|rfl)
    · obtain ⟨a,h,rfl⟩ := (e.members _ _).mp m
      exact ⟨a,(M.adjoin_iff _ _ _).mpr (.inl h),rfl⟩
    · exact ⟨_,(M.adjoin_iff _ _ _).mpr (.inr rfl),rfl⟩

theorem finite_word_in {n : M.obj} (hn : M.mem n M.omega)
    {t : V.obj} (sub : V.sub t (e.j n)) :
    ∃ a, M.sub a n ∧ e.j a = t := by
  have nat : V.mem (e.j n) V.omega := e.natural ▸ (e.mem n M.omega).mpr hn
  have base : V.mem V.empty (e.j (M.power n)) := by
    rw [← e.zero]
    exact (e.mem _ _).mpr ((M.laws.power_spec _ _).mpr
      (fun _ h => (M.laws.empty_spec _ h).elim))
  have step (B x) (h : V.mem B (e.j (M.power n))) (k : V.mem x (e.j n)) :
      V.mem (V.adjoin B x) (e.j (M.power n)) := by
    obtain ⟨a,u,rfl⟩ := (e.members _ _).mp h
    obtain ⟨y,b,rfl⟩ := (e.members _ _).mp k
    rw [← lift_adjoin e]
    apply (e.mem _ _).mpr
    apply (M.laws.power_spec _ _).mpr
    intro j m
    exact ((M.adjoin_iff _ _ _).mp m).elim ((M.laws.power_spec _ _).mp u j)
      (fun d => d.symm ▸ b)
  obtain ⟨a,h,d⟩ := (e.members _ _).mp (closed_finite base step sub (finite_of_le (sub_bound sub) nat))
  exact ⟨a,(M.laws.power_spec _ _).mp h,d⟩

theorem descend_dyadic {x : V.obj} (real : V.mem x (C V)) (ev : Eventual V V.omega x) :
    ∃ a, M.mem a (C M) ∧ Eventual M M.omega a ∧ e.j a = x := by
  obtain ⟨m,hm,t⟩ := ev
  rw [← e.natural] at hm
  obtain ⟨n,hn,rfl⟩ := (e.members _ _).mp hm
  obtain ⟨u,h,l⟩ := trace V x (e.j n)
  obtain ⟨a,_,rfl⟩ := finite_word_in e hn ((V.laws.power_spec _ _).mp h)
  classical
  let b := if _ : V.mem (e.j n) x then M.one else M.empty
  have bit : V.mem (e.j n) x ↔ M.mem M.empty b := by
    unfold b
    split
    · rename_i k
      exact ⟨fun _ => (M.mem_succ _ _).mpr (.inr rfl),fun _ => k⟩
    · rename_i k
      exact ⟨fun v => (k v).elim,fun v => (M.laws.empty_spec _ v).elim⟩
  obtain ⟨y,w⟩ := M.cut M.omega (push a (push n (push M.empty (M.env b))))
    (fun s => M.mem (s 0) (s 1) ∨ (¬M.mem (s 0) (s 2) ∧ M.mem (s 3) (s 4))) (by int16410)
  change ∀ j, M.mem j y ↔ M.mem j M.omega ∧ (M.mem j a ∨ (¬M.mem j n ∧ M.mem M.empty b)) at w
  have ry : M.mem y (C M) := (M.laws.power_spec _ _).mpr fun _ q => ((w _).mp q).1
  have eq : e.j y = x := by
    apply V.laws.ext
    intro i
    by_cases hi : V.mem i V.omega
    · have hi' := hi
      rw [← e.natural] at hi'
      obtain ⟨j,hj,rfl⟩ := (e.members _ _).mp hi'
      rw [e.mem,w,and_iff_right hj,← e.mem j a,l,e.mem j n,← bit]
      by_cases z : M.mem j n
      · simp only [z,true_and,not_true_eq_false,false_and,or_false]
      · have d := t _ hi (fun g => z ((e.mem _ _).mp g))
        simp only [z,false_and,false_or,not_false_eq_true,true_and,d]
    · exact ⟨fun p => (hi ((V.laws.power_spec _ _).mp ((lift_real e _).mpr ry) _ p)).elim,
        fun p => (hi ((V.laws.power_spec _ _).mp real _ p)).elim⟩
  refine ⟨y,ry,⟨n,hn,?_⟩,eq⟩
  intro j hj out
  rw [← e.mem j y,← e.mem n y,eq]
  have q : V.mem (e.j j) V.omega := e.natural ▸ (e.mem _ _).mpr hj
  exact t _ q (fun h => out ((e.mem _ _).mp h))

theorem lift_valid {p : M.obj} (a : Valid M p) : Valid V (e.j p) := by
  obtain ⟨A,s,u⟩ := a.2.2.1
  refine ⟨?_,?_,⟨e.j A,lift_count e s,?_⟩,?_⟩
  · intro t h
    obtain ⟨z,m,rfl⟩ := (e.members _ _).mp h
    obtain ⟨x,y,hx,hy,rfl⟩ := a.1 _ m
    exact ⟨_,_,(lift_real e _).mpr hx,(lift_real e _).mpr hy,e.ordered x y⟩
  · intro x y z h k
    obtain ⟨i,j,b,rfl,rfl⟩ := descend_entry e a h
    obtain ⟨v,w,d,l,rfl⟩ := descend_entry e a k
    obtain rfl := e.inj _ _ l
    exact congrArg e.j (a.2.1 _ _ _ b d)
  · intro x
    constructor
    · intro h
      obtain ⟨i,t,rfl⟩ := (e.members _ _).mp h
      obtain ⟨j,m⟩ := (u _).mp t
      exact ⟨_,(e.graph _ _ _).mpr m⟩
    · rintro ⟨y,m⟩
      obtain ⟨i,j,b,rfl,_⟩ := descend_entry e a m
      exact (e.mem _ _).mpr ((u _).mpr ⟨j,b⟩)
  · intro x hx w
    obtain ⟨i,t,d,rfl⟩ := descend_dyadic e hx w
    rw [← e.zero]
    exact (e.graph _ _ _).mpr (a.2.2.2 _ t d)

end IU13B2.Dyadic.FirstTrace
