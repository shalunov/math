import CheckRelation

/-! Genericity for the two directions of the comparison. Only ground
dense sets specified by first-order formulas are used. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
universe u
namespace IU16410.NameProof

variable (M : ZFCModel.{u})

def Decision (P T σ x q : M.obj) : Prop :=
  Cell M T σ x q ∨
  (∃ ρ r, M.mem r P ∧ M.atPair σ ρ r ∧ M.sub r q ∧
    ¬ ∃ t, Extends M P q t ∧ LeftRead M T ρ x t) ∨
  (∃ z, M.mem z x ∧ ¬ ∃ t, Extends M P q t ∧ RightRead M P T σ z t)

variable {M}
theorem dDecision : FO M (fun s => Decision M (s 1) (s 2) (s 3) (s 4) (s 0)) := by
  unfold Decision
  repeat' first | apply dLeft | apply dRight | apply dCell | apply dExt | apply dmem | apply dent | apply dsub | apply dand | apply dor | apply dnot | apply dex

theorem decide_dense {D P T σ x : M.obj} (fixed : Fixed M D P T)
    (hs : M.mem σ D) (hx : M.mem x D) (p) (hp : M.mem p P) :
    ∃ q, Extends M P p q ∧ Decision M P T σ x q := by
  classical
  by_contra h
  refine h ⟨p,⟨hp,fun _ a => a⟩, .inl ((fixed _ _ _ hs hx hp).mpr ⟨?_,?_⟩)⟩
  · intro ρ r q hr ha hq hrq
    exact Classical.byContradiction fun hn => h ⟨q,hq,.inr (.inl ⟨_,_,hr,ha,hrq,hn⟩)⟩
  · intro z q hz hq
    exact Classical.byContradiction fun hn => h ⟨q,hq,.inr (.inr ⟨z,hz,hn⟩)⟩

theorem sub_trans {p q t : M.obj} (hp : M.sub p q) (hq : M.sub q t) :
    M.sub p t := fun z hz => hq z (hp z hz)

variable (E : CohenExtension.{u})

def InG (p : E.ground.obj) := E.extension.mem (E.includeGround p) E.generic

variable {E} {P T σ ρ x z r : E.ground.obj}
variable (hP : ∀ p, E.ground.mem p P ↔ E.ground.AddCondition p)
include hP

theorem cond {p} (h : InG E p) : E.ground.mem p P :=
  (hP p).mpr (TraceRealization.condition_of_generic (E := E) h)

theorem meets_fo {a : (Nat → E.ground.obj) → Prop} (h : FO E.ground a)
    (v : Nat → E.ground.obj)
    (dense : ∀ p, E.ground.mem p P → ∃ q, Extends E.ground P p q ∧ a (push q v)) :
    ∃ q, InG E q ∧ a (push q v) := by
  obtain ⟨d,hd⟩ := separate h v P
  have hD : E.ground.Dense d := by
    refine ⟨fun p hp => (hP p).mp ((hd p).mp hp).1, ?_⟩
    intro p hp
    obtain ⟨q,hq,hφ⟩ := dense p ((hP _).mpr hp)
    exact ⟨q,(hd _).mpr ⟨hq.1,hφ⟩,hq.2⟩
  obtain ⟨q,hq,hg⟩ := E.meets _ hD
  exact ⟨q,hg,((hd _).mp hq).2⟩

theorem meets_below {a : (Nat → E.ground.obj) → E.ground.obj → Prop}
    (h : FO E.ground (fun s => a (fun i => s (i+3)) (s 0))) (v : Nat → E.ground.obj)
    {p} (hp : InG E p)
    (dense : ∀ q, Extends E.ground P p q → ∃ t, Extends E.ground P q t ∧ a v t) :
    ∃ t, InG E t ∧ a v t := by
  have hf : FO E.ground (fun s => a (fun i => s (i+3)) (s 0) ∨
      ¬ ∃ r, Extends E.ground (s 1) (s 0) r ∧ E.ground.sub (s 2) r) := by
    apply dor h
    repeat' first | apply dExt | apply dsub | apply dnot | apply dex | apply dand
  have hd (q) (hq : E.ground.mem q P) :
      ∃ t, Extends E.ground P q t ∧ (a v t ∨
        ¬ ∃ r, Extends E.ground P t r ∧ E.ground.sub p r) := by
    by_cases h' : ∃ r, Extends E.ground P q r ∧ E.ground.sub p r
    · obtain ⟨r,hr,hpr⟩ := h'
      obtain ⟨t,ht,hφ⟩ := dense r ⟨hr.1,hpr⟩
      exact ⟨t,⟨ht.1,sub_trans (M := E.ground) hr.2 ht.2⟩,.inl hφ⟩
    · exact ⟨q,⟨hq,fun _ hq' => hq'⟩,.inr h'⟩
  obtain ⟨t,ht,hφ⟩ := meets_fo (E := E) hP hf (push P (push p v)) hd
  obtain ⟨r,hr,htr,hpr⟩ := E.directed _ _ ht hp
  exact ⟨t,ht,hφ.resolve_right fun hn => hn ⟨r,⟨cond (E := E) hP hr,htr⟩,hpr⟩⟩

theorem generic_left {p} (hp : InG E p)
    (dense : ∀ q, Extends E.ground P p q →
      ∃ t, Extends E.ground P q t ∧ LeftRead E.ground T ρ x t) :
    ∃ t, InG E t ∧ LeftRead E.ground T ρ x t :=
  meets_below (E := E) hP (a := fun v t => LeftRead E.ground (v 0) (v 1) (v 2) t)
    (dLeft (M := E.ground) 3 4 5 0) (push T (push ρ fun _ => x)) hp dense

theorem generic_right {p} (hp : InG E p)
    (dense : ∀ q, Extends E.ground P p q →
      ∃ t, Extends E.ground P q t ∧ RightRead E.ground P T σ z t) :
    ∃ t, InG E t ∧ RightRead E.ground P T σ z t :=
  meets_below (E := E) hP (a := fun v t => RightRead E.ground (v 0) (v 1) (v 2) (v 3) t)
    (dRight (M := E.ground) 3 4 5 6 0) (push P (push T (push σ fun _ => z))) hp dense

theorem generic_decision {D} (fixed : Fixed E.ground D P T)
    (hs : E.ground.mem σ D) (hx : E.ground.mem x D) :
    ∃ q, InG E q ∧ Decision E.ground P T σ x q :=
  meets_fo (E := E) hP dDecision (push P (push T (push σ fun _ => x))) (decide_dense fixed hs hx)

end IU16410.NameProof
