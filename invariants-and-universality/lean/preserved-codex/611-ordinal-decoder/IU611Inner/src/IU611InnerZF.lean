import IU611Submodel

/-! ZF (all scheme instances) in the relative constructible model.
No instance of Choice, transitive external universe, or standard ω. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u}
variable [z : ZF M] {a b c d e f g i j x y t : M.obj}
variable {E : Context M α} {p q v w h k s : M.obj}

variable (ha : M.isTrans a)

theorem upOne (s : Nat → (model ha).obj) (φ : Formula) (x : (model ha).obj) :
    φ.holds (model ha).mem (push x s) ↔
      InL M a φ (push ((inc ha).up x) (fun i => (inc ha).up (s i))) := by
  rw [upHolds ha,upPush ha s x]

theorem upTwo (s : Nat → (model ha).obj) (φ : Formula) (x y : (model ha).obj) :
    φ.holds (model ha).mem (push y (push x s)) ↔
      InL M a φ (push ((inc ha).up y) (push ((inc ha).up x) (fun i => (inc ha).up (s i)))) := by
  rw [upOne ha,upPush ha s x]

theorem modelZF : ZF (model ha) := by
  let N := model ha
  let j := inc ha
  refine ⟨?_,fun x => z.empty_spec (j.up x),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro b c h
    apply j.injective
    apply z.ext
    intro x
    rw [j.members,j.members]
    exact exists_congr fun y => and_congr (h y) Iff.rfl
  · intro b c x
    exact (z.pair_spec (j.up b) (j.up c) (j.up x)).trans
      (or_congr ⟨j.injective,congrArg j.up⟩ ⟨j.injective,congrArg j.up⟩)
  · intro b x
    refine (z.union_spec (j.up b) (j.up x)).trans ⟨?_,?_⟩
    · rintro ⟨y,hy,hx⟩
      obtain ⟨i,hi,rfl⟩ := (j.members _ _).mp hy
      exact ⟨_,hi,hx⟩
    rintro ⟨y,hy,hx⟩
    exact ⟨j.up y,hy,hx⟩
  · intro b x
    exact ((Classical.choose_spec (powerL ha b.property)).2 (j.up x)).trans
      ((and_iff_right x.property).trans j.sub)
  · have h (b : N.obj) : N.inductiveSet b ↔ M.inductiveSet (j.up b) := by
      constructor
      · intro e
        refine ⟨e.1,fun x hx => ?_⟩
        obtain ⟨i,hi,rfl⟩ := (j.members _ _).mp hx
        exact e.2 _ hi
      exact fun e => ⟨e.1,fun x hx => e.2 (j.up x) hx⟩
    exact ⟨(h N.omega).mpr z.infinity.1,fun b hb => j.sub.mp (z.infinity.2 _ ((h b).mp hb))⟩
  · intro b ne
    obtain ⟨x,hx,k⟩ := z.foundation (j.up b) (fun e => ne (j.injective e))
    obtain ⟨i,hi,rfl⟩ := (j.members _ _).mp hx
    exact ⟨_,hi,fun x hx => k (j.up x) hx⟩
  · intro φ s b
    obtain ⟨w,hw,k⟩ := separateL ha b.property φ (r:=fun i => j.up (s i)) (fun i => (s i).property)
    exact ⟨⟨_,hw⟩,fun x => (k (j.up x)).trans (and_congr Iff.rfl (upOne ha s φ x).symm)⟩
  · intro φ s b h
    let r := fun i => j.up (s i)
    have d (x) (hx : M.mem x (j.up b)) : ∃ y,
        (Inner M a y ∧ InL M a φ (push y (push x r))) ∧
        ∀ v, Inner M a v ∧ InL M a φ (push v (push x r)) → v = y := by
      obtain ⟨i,hi,rfl⟩ := (j.members _ _).mp hx
      obtain ⟨y,hy,k⟩ := h _ hi
      refine ⟨_,⟨y.property,(upTwo ha s φ i y).mp hy⟩,?_⟩
      rintro v ⟨hv,p⟩
      exact congrArg j.up (k ⟨_,hv⟩ ((upTwo ha s φ i ⟨v,hv⟩).mpr p))
    obtain ⟨w,hw,k⟩ := replaceL ha b.property φ (r:=r) (fun i => (s i).property) d
    refine ⟨⟨_,hw⟩,fun y => (k (j.up y)).trans ⟨?_,?_⟩⟩
    · rintro ⟨x,hx,_,p⟩
      obtain ⟨i,hi,rfl⟩ := (j.members _ _).mp hx
      exact ⟨_,hi,(upTwo ha s φ i y).mpr p⟩
    rintro ⟨x,hx,p⟩
    exact ⟨j.up x,hx,y.property,(upTwo ha s φ x y).mp p⟩
  · intro f x y h k
    have u (v) (hv : M.atPair (j.up f) (j.up x) v) : v = j.up y := by
      exact congrArg j.up (k ⟨_,edgeDown ha f.property hv⟩ hv)
    apply j.injective
    change get M (j.up f) (j.up x) = j.up y
    unfold get
    rw [ite_eq_left ⟨j.up y,h,u⟩]
    exact z.application _ _ _ h u
  intro b
  exact ((Classical.choose_spec (firstL ha)).2 (j.up b)).trans
    (and_congr (innerOrdinalIff ha b) (innerShort ha b))

end IU611.L
