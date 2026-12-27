import LN8111Enumeration

/-! Literal pair sets, singleton and empty sections, and the
specialization to the original Witnesses predicate. -/
open IU16410 IU823FO IU821FO IU8111 IU8111DC
noncomputable section
namespace IU8111DC.LN
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}
variable {r : Real M} {q w n : N M} {p : Plays M} {f : Fn M}

variable {P : Triple M → Prop} {G D : M.obj}

theorem Enumeration.pairs (l : Enumeration P G D) (i : N M) (z : M.obj) :
    M.mem z (read M G i.v) ↔ ∃ (p : Plays M) (y : Real M),
      z = M.ordered (addr p) y.v ∧ P (p,y) ∧ (triple M).test (read M G i.v) (p,y) := by
  constructor
  · intro a
    obtain ⟨⟨p,y⟩,e⟩ := (l.graphs.2.2 i).1 z a
    rw [e] at a
    exact ⟨p,y,e,l.sound i (p,y) a,a⟩
  rintro ⟨p,y,rfl,_,a⟩
  exact a

theorem Enumeration.sections (l : Enumeration P G D) (i : N M) (p : Plays M) :
    ((plays M).test (read M D i.v) p ∧
      ∃ y, P (p,y) ∧ ∀ x : Real M, M.mem (M.ordered (addr p) x.v) (read M G i.v) ↔ x = y) ∨
    (¬ (plays M).test (read M D i.v) p ∧
      ∀ x : Real M, ¬ M.mem (M.ordered (addr p) x.v) (read M G i.v)) := by
  by_cases h : (plays M).test (read M D i.v) p
  · obtain ⟨y,m⟩ := (l.defined i p).mp h
    refine .inl ⟨h,y,l.sound i (p,y) m,fun x => ⟨fun b => l.single i p x y b m,?_⟩⟩
    rintro rfl
    exact m
  exact .inr ⟨h,fun x b => h ((l.defined i p).mpr ⟨x,b⟩)⟩

theorem Enumeration.domain_iff (l : Enumeration P G D) (p : Plays M) :
    (∃ y, P (p,y)) ↔ ∃ i : N M, (plays M).test (read M D i.v) p := by
  constructor
  · rintro ⟨y,b⟩
    obtain ⟨i,a⟩ := (l.covers p y).mp b
    exact ⟨i,(l.defined i p).mpr ⟨y,a⟩⟩
  rintro ⟨i,h⟩
  obtain ⟨y,a⟩ := (l.defined i p).mp h
  exact ⟨y,l.sound i (p,y) a⟩

theorem Enumeration.decoded (l : Enumeration P G D) :
    ∃ r : Real M, Well r ∧ Thin r ∧
      (∀ (i : N M) p, (plays M).test (read M D i.v) p →
        Isolated r (addr p) (lo i) (hi i) ∧
        (triple M).test (read M G i.v) (p,output r (addr p) (lo i) (hi i))) ∧
      ∀ (i : N M) (Q : Triple M → Prop), (triple M).Borel Q →
        (plays M).Borel (fun p => (plays M).test (read M D i.v) p ∧
          Q (p,output r (addr p) (lo i) (hi i))) := by
  obtain ⟨r,w,h,_,a,c⟩ := l.slots
  refine ⟨r,w,h,?_,?_⟩
  · intro i p d
    have b := (c i p _).mpr ⟨d,rfl⟩
    exact ⟨((graph_test r i _).mp ((a i p _).mp b).1).1,b⟩
  intro i Q v
  have eq : (fun p : Plays M => (plays M).test (read M D i.v) p ∧
      Q (p,output r (addr p) (lo i) (hi i))) =
      (fun p => ∃ y, (triple M).test (read M G i.v) (p,y) ∧ Q (p,y)) := by
    funext p
    apply propext
    constructor
    · exact fun z => ⟨_,(c i p _).mpr ⟨z.1,rfl⟩,z.2⟩
    rintro ⟨y,m,b⟩
    obtain ⟨d,e⟩ := (c i p y).mp m
    exact ⟨d,e ▸ b⟩
  exact (congrArg (plays M).Borel eq).mpr (l.readback i Q v)

/-- The original play, outcome, incident real and avoidance predicate,
with an internal countable sequence of partial Borel graphs. -/
theorem witnesses_lusin_novikov (M : Model.{u}) (dc : DC M) (F : M.obj)
    (b : BorelIncidence M F) (t : Sections M F) :
    ∃ G D, Enumeration (Witnesses M F) G D ∧
      (∀ (p : Plays M) (y : Real M),
        (Member M F (outcome p.1.val p.2.val) y ∧ ¬Trapped p.1.val y) ↔
          ∃ i : N M, M.mem (M.ordered (addr p) y.v) (read M G i.v)) ∧
      ∀ p, Escape M F p ↔ ∃ i : N M, (plays M).test (read M D i.v) p := by
  obtain ⟨G,D,h⟩ := lusin_novikov M dc (Witnesses M F)
    (witnesses_borel F b) (witnesses_countable F t)
  exact ⟨G,D,h,h.covers,h.domain_iff⟩

end IU8111DC.LN
