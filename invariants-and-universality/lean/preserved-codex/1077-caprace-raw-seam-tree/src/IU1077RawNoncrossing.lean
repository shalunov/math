import IU1077IncidenceFilling
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing
variable {G : Type} [Group G] {f : E →* G}
namespace Raw
variable {L p q : List (Port f)} {a b c : Port f} {i j k l : ℕ}

/-- Occurrence in the unmodified ordered list, with the bound implicit in lookup. -/
def At (L : List (Port f)) (i : ℕ) (a : Port f) := L[i]? = some a

theorem At.lt (h : At L i a) : i < L.length :=
  (List.getElem?_eq_some_iff.mp h).choose

theorem At.mem (h : At L i a) : a ∈ L :=
  List.mem_iff_getElem.mpr ⟨i,List.getElem?_eq_some_iff.mp h⟩

theorem At.unique (h : L.Nodup) (s : At L i a) (t : At L j a) : i = j := by
  obtain ⟨hi,ei⟩ := List.getElem?_eq_some_iff.mp s
  obtain ⟨hj,ej⟩ := List.getElem?_eq_some_iff.mp t
  exact h.getElem_inj_iff.mp (ei.trans ej.symm)

def outside (t i : ℕ) := i < t ∨ t+1 < i
def eraseTwo (t i : ℕ) := if i ≤ t then i else i-2
def skipTwo (t i : ℕ) := if i < t then i else i+2
def Fresh (p q : List (Port f)) (a : Port f) :=
  ∀ b ∈ p ++ q, b.key < a.key

theorem split_at : At (p ++ a :: mate a :: q) i b ↔
    (i = p.length ∧ b = a) ∨ (i = p.length+1 ∧ b = mate a) ∨
    (outside p.length i ∧ At (p ++ q) (eraseTwo p.length i) b) := by
  unfold At outside eraseTwo
  by_cases h : i < p.length
  · rw [ite_eq_left h.le,List.getElem?_append_left h,List.getElem?_append_left h]
    simp [h,h.ne,show i ≠ p.length + 1 by omega]
  rw [List.getElem?_append_right (le_of_not_gt h)]
  by_cases he : i = p.length
  · subst i; simp [eq_comm]
  by_cases he' : i = p.length + 1
  · subst i; simp [eq_comm]
  have hr : p.length + 1 < i := by omega
  rw [ite_eq_right (by omega : ¬ i ≤ p.length),List.getElem?_append_right (by omega),
    show i - p.length = i - 2 - p.length + 1 + 1 by omega]
  simp only [he,he',hr,or_true,true_and,false_and,false_or,List.getElem?_cons_succ]

theorem first (p q : List (Port f)) (a : Port f) :
    At (p ++ a :: mate a :: q) p.length a := split_at.mpr (.inl ⟨rfl,rfl⟩)

theorem second (p q : List (Port f)) (a : Port f) :
    At (p ++ a :: mate a :: q) (p.length+1) (mate a) :=
  split_at.mpr (.inr (.inl ⟨rfl,rfl⟩))

theorem retained (s : At (p ++ q) i b) (a : Port f) :
    At (p ++ a :: mate a :: q) (skipTwo p.length i) b := by
  apply split_at.mpr
  right; right
  refine ⟨by unfold outside skipTwo; split <;> omega,?_⟩
  rwa [show eraseTwo p.length (skipTwo p.length i) = i by
    unfold eraseTwo skipTwo; split_ifs <;> omega]

theorem far_pair (hf : Fresh p q a)
    (s : At (p ++ a :: mate a :: q) i b) (t : At (p ++ a :: mate a :: q) k c)
    (e : b.key = c.key) (gap : i+1 < k) :
    (outside p.length i ∧ At (p ++ q) (eraseTwo p.length i) b) ∧
    (outside p.length k ∧ At (p ++ q) (eraseTwo p.length k) c) := by
  rcases split_at.mp s with ⟨hi,rfl⟩|⟨hi,rfl⟩|hi <;>
    rcases split_at.mp t with ⟨hk,rfl⟩|⟨hk,rfl⟩|hk
  · omega
  · omega
  · exact ((hf _ hk.2.mem).ne e.symm).elim
  · omega
  · omega
  · exact ((hf _ hk.2.mem).ne e.symm).elim
  · exact ((hf _ hi.2.mem).ne e).elim
  · exact ((hf _ hi.2.mem).ne e).elim
  exact ⟨hi,hk⟩

theorem erase_lt {t : ℕ} (s : outside t i) (u : outside t j) (h : i < j) :
    eraseTwo t i < eraseTwo t j := by
  unfold outside at s u
  unfold eraseTwo; split_ifs <;> omega

theorem no_alternation (h : Stitched f L)
    (s : At L i b) (t : At L j c) (u : At L k (mate b)) (v : At L l (mate c))
    (ij : i < j) (jk : j < k) (kl : k < l) : False := by
  induction h generalizing i j k l with
  | empty => exact Nat.not_lt_zero _ s.lt
  | stitch p q a _ hf ih =>
    obtain ⟨⟨oi,si⟩,⟨ok,sk⟩⟩ := far_pair hf s u rfl (by omega)
    obtain ⟨⟨oj,sj⟩,⟨ol,sl⟩⟩ := far_pair hf t v rfl (by omega)
    exact ih si sj sk sl (erase_lt oi oj ij) (erase_lt oj ok jk) (erase_lt ok ol kl)

end Raw

/-- The two pairs cannot alternate in the original linear reading order. -/
theorem Stitched.noncrossing {L : List (Port f)} (h : Stitched f L)
    (i j k l : Fin L.length) (ij : i < j) (jk : j < k) (kl : k < l) :
    ¬ (L[k] = mate L[i] ∧ L[l] = mate L[j]) := by
  rintro ⟨hik,hjl⟩
  exact Raw.no_alternation h (List.getElem?_eq_getElem i.isLt)
    (List.getElem?_eq_getElem j.isLt) ((List.getElem?_eq_getElem k.isLt).trans (congrArg some hik))
    ((List.getElem?_eq_getElem l.isLt).trans (congrArg some hjl)) ij jk kl

theorem Pattern.ports_noncrossing {x : Node f} {r : List (Dart f)} {P : PreDiagram f x r}
    (D : Pattern P) (i j k l : Fin D.ports.length) (ij : i < j) (jk : j < k) (kl : k < l) :
    ¬ (D.ports[k] = mate D.ports[i] ∧ D.ports[l] = mate D.ports[j]) :=
  D.sewn.noncrossing i j k l ij jk kl

end IU1077.Cap.Development.Incidence.Sewing
