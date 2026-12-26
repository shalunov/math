import IU11121Truth

/-! Ground Separation and Replacement for countable joins. These are
actual IU16410.Formula codes using the model's own ordered pairs. -/
open IU16410
namespace IU11121.Forcing
variable {M : Sets.{0}}

theorem first_field (laws : M.ZFC) {a b x y : M.obj}
    (h : M.ordered a b = M.ordered x y) : a = x := by
  have hh : M.mem (M.singleton x) (M.ordered a b) :=
    h.symm ▸ (laws.pair_spec _ _ _).mpr (Or.inl rfl)
  have t : M.mem a (M.singleton x) := by
    rcases (laws.pair_spec _ _ _).mp hh with g|g <;>
      rw [g] <;> exact (laws.pair_spec _ _ _).mpr (Or.inl rfl)
  exact ((laws.pair_spec _ _ _).mp t).elim id id

theorem second_field (laws : M.ZFC) {a b x y : M.obj}
    (h : M.ordered a b = M.ordered x y) : b = y := by
  have side {a b x y : M.obj} (e : M.ordered a b = M.ordered x y) : b = x ∨ b = y := by
    have m : M.mem (M.pair a b) (M.ordered x y) :=
      e ▸ (laws.pair_spec _ _ _).mpr (Or.inr rfl)
    have n : M.mem b (M.pair a b) := (laws.pair_spec _ _ _).mpr (Or.inr rfl)
    rcases (laws.pair_spec _ _ _).mp m with g|g <;> rw [g] at n
    · exact Or.inl (((laws.pair_spec _ _ _).mp n).elim id id)
    · exact (laws.pair_spec _ _ _).mp n
  rcases side h with u|u
  · exact (side h.symm).elim (fun v => u.trans ((first_field laws h).symm.trans v.symm)) Eq.symm
  · exact u

theorem map_unique (laws : M.ZFC) {f a b i y : M.obj} (m : M.Map f a b)
    (h : M.atPair f i y) : y = M.app f i := by
  obtain ⟨j,_,e⟩ := m.1 _ h
  obtain rfl := first_field laws e
  exact second_field laws e

namespace Syntax
def ex (p : Formula) : Formula := .imp (.all (.imp p .bot)) .bot
def both (p q : Formula) : Formula := .imp (.imp p (.imp q .bot)) .bot
def either (p q : Formula) : Formula := .imp (.imp p .bot) q
def iffF (p q : Formula) : Formula := both (.imp p q) (.imp q p)

def pair (i j k : ℕ) : Formula :=
  .all (iffF (.mem 0 (k+1)) (either (.eq 0 (i+1)) (.eq 0 (j+1))))

def ordered (i j k : ℕ) : Formula :=
  ex (ex (both (pair (i+2) (i+2) 1)
    (both (pair (i+2) (j+2) 0) (pair 1 0 (k+2)))))

def entry (f i j : ℕ) : Formula :=
  ex (both (.mem 0 (f+1)) (ordered (i+1) (j+1) 0))

def subset (a b : ℕ) : Formula := .all (.imp (.mem 0 (a+1)) (.mem 0 (b+1)))
def cap (a b c : ℕ) : Formula :=
  .all (iffF (.mem 0 (c+1)) (both (.mem 0 (a+1)) (.mem 0 (b+1))))

variable (M) (s : ℕ → M.obj)
theorem holds_ex (p : Formula) :
    (ex p).holds M.mem s ↔ ∃ x, p.holds M.mem (push x s) := by
  change (¬ ∀ x, ¬ p.holds M.mem (push x s)) ↔ _
  simp only [not_forall,not_not]

theorem holds_both (p q : Formula) :
    (both p q).holds M.mem s ↔ p.holds M.mem s ∧ q.holds M.mem s := by
  change (¬ (p.holds M.mem s → ¬ q.holds M.mem s)) ↔ _
  simp only [not_imp,not_not]

theorem holds_either (p q : Formula) :
    (either p q).holds M.mem s ↔ p.holds M.mem s ∨ q.holds M.mem s := by
  change ((¬ p.holds M.mem s) → q.holds M.mem s) ↔ _
  rw [imp_iff_not_or,not_not]

theorem holds_iff (p q : Formula) :
    (iffF p q).holds M.mem s ↔ (p.holds M.mem s ↔ q.holds M.mem s) := by
  rw [iffF,holds_both,Formula.holds,Formula.holds]
  exact iff_iff_implies_and_implies.symm

theorem holds_pair (laws : M.ZFC) (i j k : ℕ) :
    (pair i j k).holds M.mem s ↔ s k = M.pair (s i) (s j) := by
  rw [pair,Formula.holds]
  simp only [holds_iff,holds_either,Formula.holds,push]
  exact ⟨fun h => laws.ext _ _ (fun x => (h x).trans (laws.pair_spec _ _ _).symm),
    fun h x => h.symm ▸ laws.pair_spec _ _ x⟩

theorem holds_ordered (laws : M.ZFC) (i j k : ℕ) :
    (ordered i j k).holds M.mem s ↔ s k = M.ordered (s i) (s j) := by
  simp only [ordered,holds_ex,holds_both,holds_pair M _ laws,push]
  constructor
  · rintro ⟨a,b,rfl,rfl,h⟩
    exact h
  · exact fun h => ⟨_,_,rfl,rfl,h⟩

theorem holds_entry (laws : M.ZFC) (f i j : ℕ) :
    (entry f i j).holds M.mem s ↔ M.atPair (s f) (s i) (s j) := by
  simp only [entry,holds_ex,holds_both,holds_ordered M _ laws,Formula.holds,push]
  exact ⟨fun ⟨_,h,e⟩ => show M.mem (M.ordered _ _) (s f) from e ▸ h,fun h => ⟨_,h,rfl⟩⟩

theorem holds_cap (a b c : ℕ) :
    (cap a b c).holds M.mem s ↔ ∀ z, M.mem z (s c) ↔ M.mem z (s a) ∧ M.mem z (s b) := by
  simp only [cap,Formula.holds,holds_iff,holds_both,push]

end Syntax
end IU11121.Forcing
