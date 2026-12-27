import NamedFrames1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {V F N W U H C D E p q i : M.obj}

def TrueAt (M : ZFCModel.{0}) (U p C : M.obj) :=
  Large M U (fun Y => M.mem (M.app p Y) C)

/-- The satisfaction relation of the small family is itself a set of M. -/
theorem FrameModel.truth_table (m : FrameModel M X V F N W U H) :
    ∃ T, M.Rel H F T (TrueAt M U) := by
  obtain ⟨T,t⟩ := M.relate H F (M.env U)
    (fun s => ∃ A, M.mem A (s 2) ∧ ∀ Y x, M.mem Y A → M.atPair (s 0) Y x → M.mem x (s 1))
    (by sets16410)
  change M.Rel H F T (fun p C => ∃ A, M.mem A U ∧ ∀ Y x, M.mem Y A →
    M.atPair p Y x → M.mem x C) at t
  refine ⟨T,t.1,fun p C hp hc => (t.2 _ _ hp hc).trans ?_⟩
  constructor
  · rintro ⟨A,a,b⟩
    exact ⟨A,a,fun Y h => b _ _ h ((m.frame p hp).2 Y (m.witness.ultra.sub a _ h)).2⟩
  · rintro ⟨A,a,b⟩
    refine ⟨A,a,?_⟩
    intro Y x h px
    rw [← map_at (m.frame p hp) px]
    exact b _ h

theorem FrameModel.not_iff (m : FrameModel M X V F N W U H) (hp : M.mem p H)
    (d : ∀ x, M.mem x D ↔ M.mem x V ∧ ¬M.mem x C) :
    TrueAt M U p D ↔ ¬TrueAt M U p C := by
  have u := m.witness.ultra
  have a := m.frame _ hp
  constructor
  · intro t v
    obtain ⟨Y,_,h,k⟩ := (Large.both t v u).hit u
    exact ((d _).mp h).2 k
  · intro n
    obtain ⟨A,b⟩ := M.cut W (push p (M.env C))
      (fun s => ∃ x, M.atPair (s 1) (s 0) x ∧ M.mem x (s 2)) (by sets16410)
    change ∀ Y, M.mem Y A ↔ M.mem Y W ∧ ∃ x, M.atPair p Y x ∧ M.mem x C at b
    obtain ⟨B,c⟩ := M.cut W (M.env A) (fun s => ¬M.mem (s 0) (s 1)) (by sets16410)
    rcases u.either (A := A) (fun _ h => ((b _).mp h).1) c with l|l
    · apply False.elim
      apply n
      refine ⟨A,l,?_⟩
      intro Y h
      obtain ⟨_,x,e,g⟩ := (b _).mp h
      rw [map_at a e]
      exact g
    · refine ⟨B,l,?_⟩
      intro Y h
      obtain ⟨w,z⟩ := (c _).mp h
      exact (d _).mpr ⟨(a.2 _ w).1,fun t => z ((b _).mpr ⟨w,_,(a.2 _ w).2,t⟩)⟩

theorem FrameModel.and_iff (m : FrameModel M X V F N W U H)
    (e : ∀ x, M.mem x E ↔ M.mem x C ∧ M.mem x D) :
    TrueAt M U p E ↔ TrueAt M U p C ∧ TrueAt M U p D := by
  exact ⟨fun t => ⟨Large.mono t (fun _ h => ((e _).mp h).1),
    Large.mono t (fun _ h => ((e _).mp h).2)⟩,fun ⟨a,b⟩ =>
      (Large.both a b m.witness.ultra).mono (fun _ h => (e _).mpr h)⟩

def Quantify (M : ZFCModel.{0}) (V i C D : M.obj) :=
  ∀ a, M.mem a D ↔ M.mem a V ∧ ∃ b, M.mem b C ∧ ExceptAt M i a b

theorem Calculus.exists_set (cal : Calculus M X V F) (hc : M.mem C F) (i : M.obj) :
    ∃ D, M.mem D F ∧ Quantify M V i C D := by
  obtain ⟨L,l⟩ := M.relate M.omega M.omega (M.env i)
    (fun s => s 0 = s 1 ∧ s 0 ≠ s 2) (by sets16410)
  change M.Rel M.omega M.omega L (fun j k => j = k ∧ j ≠ i) at l
  obtain ⟨D,h,d⟩ := cal.join cal.top hc (L := L) l.1 (no_links M)
  refine ⟨D,h,fun a => (d _).trans (and_congr_right fun ha => ?_)⟩
  constructor
  · rintro ⟨b,hb,p,_⟩
    refine ⟨b,hb,?_⟩
    intro j x y n t
    have u := (pair_domain ((cal.space _).mp ha) t).1
    exact p _ _ x y ((l.2 _ _ u u).mpr ⟨rfl,n⟩) t
  · rintro ⟨b,hb,p⟩
    refine ⟨b,hb,?_,empty_match _ _ _⟩
    intro j k x y t
    obtain ⟨rfl,u⟩ := ((domain_rel l _ _).mp t).2.2
    exact p _ _ _ u

/-- The Tarski–Vaught witness is selected simultaneously at all Y.
    No external well-founded recursion on the model's syntax is used. -/
theorem FrameModel.exists_iff (m : FrameModel M X V F N W U H) (hp : M.mem p H)
    (hi : M.mem i M.omega) (hc : M.mem C F) (d : Quantify M V i C D) :
    TrueAt M U p D ↔ ∃ q, M.mem q H ∧
      (∀ Y, M.mem Y W → ExceptAt M i (M.app p Y) (M.app q Y)) ∧ TrueAt M U q C := by
  have mp := m.frame _ hp
  constructor
  · intro h
    obtain ⟨q,hq,k⟩ := m.closed _ _ _ _ _ hc hi hi hp hp
    have u := (row_fill_iff mp mp (m.frame _ hq)).mp k
    refine ⟨q,hq,fun _ hy => (u _ hy).1,?_⟩
    obtain ⟨A,a,b⟩ := h
    exact ⟨A,a,fun _ hy => (u _ (m.witness.ultra.sub a _ hy)).2.2 ((d _).mp (b _ hy)).2⟩
  · rintro ⟨q,_,e,A,a,b⟩
    refine ⟨A,a,fun Y hy => (d _).mpr ?_⟩
    have t := m.witness.ultra.sub a _ hy
    exact ⟨(mp.2 _ t).1,_,b _ hy,e _ t⟩

end IU1796.History
