import IU611Pure

/-! Parameter control for the ordinal reader and the membership collapse. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u} [z : ZF M]
variable {E : Frame M α}

theorem Pure.peak {x m i j : α → M.obj} (hx : Var E x) (hm : Var E m)
    (hi : Var E i) (hj : Var E j) : Pure E (fun t => Peak M (x t) (m t) (i t) (j t)) := by
  unfold Peak; repeat' first | apply Pure.graph | pureStep

theorem Pure.prior {x y : α → M.obj} (hx : Var E x) (hy : Var E y) :
    Pure E (fun t => Prior M (x t) (y t)) := by
  unfold Prior Lt3
  repeat' first | apply Pure.peak | apply Pure.graph | pureStep

theorem Pure.box {d b : α → M.obj} (hd : Var E d) (hb : Var E b) :
    Pure E (fun t => Box M (d t) (b t)) := by
  unfold Box
  repeat' first | apply Pure.peak | apply Pure.graph | pureStep

theorem Pure.numbering {b f : α → M.obj} (hb : Var E b) (hf : Var E f) :
    Pure E (fun t => Numbering M (b t) (f t)) := by
  let R := fun b f => GraphOn M f b ∧ ∀ x v, M.atPair f x v →
    ∀ y, M.mem y v ↔ ∃ i, M.mem i b ∧ Prior M i x ∧ M.atPair f i y
  refine Pure.congr (P:=fun t => R (b t) (f t)) ?_ ?_
  · unfold R; repeat' first | apply Pure.prior | apply Pure.graph | pureStep
  intro t
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h,fun x hx y => ?_⟩
    rw [k _ _ (h.2 x hx)]
    apply exists_congr
    intro i
    exact and_congr_right fun hi => and_congr Iff.rfl
      ⟨fun e => (val h e).2,fun e => e.symm ▸ h.2 _ hi⟩
  rintro ⟨h,k⟩
  refine ⟨h,fun x v e y => ?_⟩
  obtain ⟨hx,rfl⟩ := val h e
  rw [k _ hx]
  apply exists_congr
  intro i
  exact and_congr_right fun hi => and_congr Iff.rfl
    ⟨fun e => e.symm ▸ h.2 _ hi,fun e => (val h e).2⟩

theorem Pure.encode {i j t : α → M.obj} (hi : Var E i) (hj : Var E j) (ht : Var E t) :
    Pure E (fun u => Encode M (i u) (j u) (t u)) := by
  unfold Encode Address
  repeat' first | apply Pure.box | apply Pure.numbering | apply Pure.graph | pureStep

theorem Pure.termStep {s i x : α → M.obj} (hs : Var E s) (hi : Var E i) (hx : Var E x) :
    Pure E (fun t => TermStep M (s t) (i t) (x t)) := by
  unfold TermStep Add
  repeat' first | apply Pure.encode | apply Pure.graph | pureStep

theorem Pure.interpret {i x : α → M.obj} (hi : Var E i) (hx : Var E x) :
    Pure E (fun t => Interpret M (i t) (x t)) := by
  unfold Interpret Stable
  repeat' first | apply Pure.termStep | apply Pure.graph | pureStep

theorem Pure.tag {u v w : α → M.obj} (hu : Var E u) (hv : Var E v) (hw : Var E w) :
    Pure E (fun x => Tag M (u x) (v x) (w x)) := by
  unfold Tag;repeat' first | apply Pure.encode | apply Pure.graph | pureStep

theorem Pure.zip {x y w : α → M.obj} (hx : Var E x) (hy : Var E y) (hw : Var E w) :
    Pure E (fun t => Zip M (x t) (y t) (w t)) := by
  unfold Zip Baire Digit;repeat' first | apply Pure.graph | pureStep

theorem Pure.fold {b r f : α → M.obj} (hb : Var E b) (hr : Var E r) (hf : Var E f) :
    Pure E (fun x => Fold M (b x) (r x) (f x)) := by
  let P := fun b r f => GraphOn M f b ∧ ∀ x t, M.atPair f x t → ∀ y,
    M.mem y t ↔ ∃ i, M.mem i b ∧ M.atPair r i x ∧ M.atPair f i y
  refine Pure.congr (P:=fun x => P (b x) (r x) (f x)) ?_ ?_
  · unfold P;repeat' first | apply Pure.graph | pureStep
  intro x
  constructor
  · exact fun h => ⟨h.1,fun i hi => h.2 i _ (h.1.2 _ hi)⟩
  rintro ⟨hg,h⟩
  refine ⟨hg,fun i t l => ?_⟩
  obtain ⟨hi,rfl⟩ := val hg l
  exact h i hi

end IU611.L
