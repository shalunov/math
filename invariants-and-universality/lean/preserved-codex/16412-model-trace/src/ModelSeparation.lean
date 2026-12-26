import TraceClosureProof

/-! First-order comprehension in the actual models of CohenModel.
Every use of separation or replacement below produces a pure membership formula.
The auxiliary predicates are interpreted externally, including in nonstandard models. -/
set_option autoImplicit false
set_option warningAsError true
universe u
namespace IU16410.NameProof

open Formula
variable (M : ZFCModel.{u})

def FO (r : (Nat → M.obj) → Prop) : Prop :=
  ∃ f : Formula, ∀ s, f.holds M.mem s ↔ r s

variable {M} {a b : (Nat → M.obj) → Prop}
theorem dand (ha : FO M a) (hb : FO M b) : FO M (fun s => a s ∧ b s) := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨q,hq⟩ := hb
  exact ⟨p.conj q, fun s => (conj_spec (M := M) s p q).trans (and_congr (hp s) (hq s))⟩
theorem dor (ha : FO M a) (hb : FO M b) : FO M (fun s => a s ∨ b s) := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨q,hq⟩ := hb
  exact ⟨p.disj q, fun s => (disj_spec (M := M) s p q).trans (or_congr (hp s) (hq s))⟩
theorem dimp (ha : FO M a) (hb : FO M b) : FO M (fun s => a s → b s) := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨q,hq⟩ := hb
  exact ⟨p.imp q, fun s => imp_congr (hp s) (hq s)⟩
theorem diff (ha : FO M a) (hb : FO M b) : FO M (fun s => a s ↔ b s) := by
  simpa only [iff_iff_implies_and_implies] using dand (dimp ha hb) (dimp hb ha)
theorem dnot (ha : FO M a) : FO M (fun s => ¬ a s) := dimp ha ⟨.bot, fun _ => Iff.rfl⟩

variable {r : (Nat → M.obj) → M.obj → Prop}
theorem dall (h : FO M (fun s => r (fun i => s (i+1)) (s 0))) :
    FO M (fun s => ∀ x, r s x) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.all, fun s => forall_congr' fun x => hp (push x s)⟩
theorem dex (h : FO M (fun s => r (fun i => s (i+1)) (s 0))) :
    FO M (fun s => ∃ x, r s x) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.ex, fun s => (ex_spec (M := M) s p).trans (exists_congr fun x => hp (push x s))⟩

theorem deq (i j : Nat) : FO M (fun s => s i = s j) := ⟨.eq i j, fun _ => Iff.rfl⟩
theorem dmem (i j : Nat) : FO M (fun s => M.mem (s i) (s j)) := ⟨.mem i j, fun _ => Iff.rfl⟩
theorem dsub (i j : Nat) : FO M (fun s => M.sub (s i) (s j)) :=
  ⟨.subset i j, fun _ => Iff.rfl⟩
theorem dord (i j k : Nat) : FO M (fun s => s i = M.ordered (s j) (s k)) :=
  ⟨.orderedAt i j k, fun s => ordered_spec (M := M) s i j k⟩
theorem dent (i j k : Nat) : FO M (fun s => M.atPair (s i) (s j) (s k)) :=
  ⟨.entry i j k, fun s => entry_spec (M := M) s i j k⟩

theorem separate (h : FO M a) (v : Nat → M.obj) (t : M.obj) :
    ∃ b, ∀ x, M.mem x b ↔ M.mem x t ∧ a (push x v) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨b,hb⟩ := M.laws.separation p v t
  exact ⟨b, fun x => (hb x).trans (and_congr_right fun _ => hp _)⟩

theorem replaceSet (h : FO M a) (v : Nat → M.obj) (t : M.obj)
    (hex : ∀ x, M.mem x t → ∃! y, a (push y (push x v))) :
    ∃ b, ∀ y, M.mem y b ↔ ∃ x, M.mem x t ∧ a (push y (push x v)) := by
  obtain ⟨p,hp⟩ := h
  have H := M.laws.replacement p v t
  simp only [hp] at H
  exact H hex

macro "membership_formula" : tactic => `(tactic|
  repeat' first | apply dmem | apply deq | apply dord | apply dent | apply dsub | apply dand | apply dor | apply diff | apply dnot | apply dimp | apply dex | apply dall)


theorem insert_spec (a y x : M.obj) :
    M.mem x (M.sUnion (M.pair a (M.singleton y))) ↔ M.mem x a ∨ x = y := by
  rw [M.laws.union_spec]
  constructor
  · rintro ⟨b,hb,h⟩
    rcases (M.laws.pair_spec _ _ _).mp hb with rfl | rfl
    · exact .inl h
    · exact .inr (((M.laws.pair_spec _ _ _).mp h).elim id id)
  · rintro (h|rfl)
    · exact ⟨_, (M.laws.pair_spec _ _ _).mpr (.inl rfl), h⟩
    · exact ⟨_, (M.laws.pair_spec _ _ _).mpr (.inr rfl), (M.laws.pair_spec _ _ _).mpr (.inl rfl)⟩

theorem succ_spec (a x : M.obj) :
    M.mem x (M.succ a) ↔ M.mem x a ∨ x = a := insert_spec (M := M) a a x

theorem succ_eq {a b : M.obj} :
    (∀ z, M.mem z b ↔ M.mem z a ∨ z = a) ↔ b = M.succ a :=
  ⟨fun h => M.laws.ext _ _ fun z => (h z).trans (succ_spec (M := M) a z).symm,
   fun e => e.symm ▸ succ_spec (M := M) a⟩

theorem union_eq {a b : M.obj} :
    (∀ z, M.mem z b ↔ ∃ w, M.mem w a ∧ M.mem z w) ↔ b = M.sUnion a :=
  ⟨fun h => M.laws.ext _ _ fun z => (h z).trans (M.laws.union_spec a z).symm,
   fun e => e.symm ▸ M.laws.union_spec a⟩

theorem fo_equiv (h : FO M a) (hiff : ∀ s, a s ↔ b s) : FO M b := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p, fun s => (hp s).trans (hiff s)⟩

theorem dsuc (i j : Nat) : FO M (fun s => s i = M.succ (s j)) := by
  refine fo_equiv (a := fun s => ∀ z, M.mem z (s i) ↔ M.mem z (s j) ∨ z = s j)
    ?_ (fun _ => succ_eq (M := M))
  membership_formula

theorem duni (i j : Nat) : FO M (fun s => s i = M.sUnion (s j)) := by
  refine fo_equiv (a := fun s => ∀ z, M.mem z (s i) ↔ ∃ w, M.mem w (s j) ∧ M.mem z w)
    ?_ (fun _ => union_eq (M := M))
  membership_formula

theorem noCycle {x y : M.obj} (h : M.mem x y) (h' : M.mem y x) : False := by
  have hx : M.mem x (M.pair x y) := (M.laws.pair_spec _ _ _).mpr (.inl rfl)
  obtain ⟨z,hz,hmin⟩ := M.laws.foundation (M.pair x y)
    (fun e => M.laws.empty_spec x (e ▸ hx))
  rcases (M.laws.pair_spec _ _ _).mp hz with rfl | rfl
  · exact hmin _ h' ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  · exact hmin _ h hx

end IU16410.NameProof
