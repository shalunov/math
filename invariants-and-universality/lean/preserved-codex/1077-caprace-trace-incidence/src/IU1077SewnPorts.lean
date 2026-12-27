import IU1077SpurReduction
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU1077.Cap.Development.Incidence
variable {G : Type} [Group G] {f : E →* G}
namespace Sewing

/-- The natural number names a seam, not a chamber label. Occurrences
of the same developed dart can belong to different seams. -/
structure Port (f : E →* G) where
  key : ℕ
  dart : Dart f

def mate (a : Port f) : Port f := ⟨a.key,flip f a.dart⟩

@[simp] theorem mate_mate (a : Port f) : mate (mate a) = a := by
  simp [mate,flip_flip]

theorem mate_ne (a : Port f) : mate a ≠ a := fun h => flip_ne a.dart (congrArg Port.dart h)

def labels (l : List (Port f)) := l.map Port.dart
def turn (l : List (Port f)) := l.reverse.map mate

theorem labels_turn (l : List (Port f)) : labels (turn l) = reversed f (labels l) := by
  simp only [labels,turn,reversed,List.map_reverse,List.map_map]; rfl

theorem turn_turn (l : List (Port f)) : turn (turn l) = l := by
  simp [turn,List.map_reverse,Function.comp_def]

/-- An explicit noncrossing sewing of the cut-open contour. At each
stage two fresh, consecutive, oppositely oriented ports are sewn.
Reading the proof backwards deletes the pairs successively. -/
inductive Stitched (f : E →* G) : List (Port f) → Prop
  | empty : Stitched f []
  | stitch (p q : List (Port f)) (a : Port f) : Stitched f (p ++ q) →
      (∀ b ∈ p ++ q, b.key < a.key) → Stitched f (p ++ a :: mate a :: q)

variable {L : List (Port f)} {a b : Port f}

theorem mark {r : List (Dart f)} (c : Closes f r) :
    ∃ L, labels L = r ∧ Stitched f L := by
  induction c with
  | nil => exact ⟨[],rfl,.empty⟩
  | pair l r d _ ih =>
    obtain ⟨L,hL,hc⟩ := ih
    obtain ⟨p,q,rfl,hp,hq⟩ := List.map_eq_append_iff.mp hL
    let a : Port f := ⟨((p ++ q).map Port.key).sum + 1,d⟩
    refine ⟨_,?_,.stitch p q a hc ?_⟩
    · rw [labels,List.map_append,hp,List.map_cons,List.map_cons,hq]; rfl
    intro b hb
    exact Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_map.mpr ⟨b,hb,rfl⟩))

theorem Stitched.distinct (h : Stitched f L) : L.Nodup := by
  induction h with
  | empty => exact .nil
  | stitch p q d _ hf ih =>
    have hd : d ∉ p ++ q := fun h => Nat.lt_irrefl d.key (hf d h)
    have he : mate d ∉ p ++ q := fun h => Nat.lt_irrefl d.key (hf (mate d) h)
    apply List.perm_middle.nodup_iff.mpr
    have hh := List.perm_middle (a := mate d) (l₁ := p) (l₂ := q)
    apply (hh.cons d).nodup_iff.mpr
    exact .cons (by simpa only [List.mem_cons,not_or] using And.intro (mate_ne d).symm hd)
      (.cons he ih)

theorem Stitched.closed (h : Stitched f L) : ∀ a ∈ L, mate a ∈ L := by
  induction h with
  | empty => simp
  | stitch p q d _ _ ih =>
    intro a ha
    simp only [List.mem_append,List.mem_cons] at ha ⊢
    rcases ha with hp|rfl|rfl|hq
    · exact (List.mem_append.mp (ih a (List.mem_append_left _ hp))).imp_right
        fun k => .inr (.inr k)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inl (mate_mate d))
    exact (List.mem_append.mp (ih a (List.mem_append_right _ hq))).imp_right
      fun k => .inr (.inr k)

theorem Stitched.by_key (h : Stitched f L) :
    ∀ a ∈ L, ∀ b ∈ L, a.key = b.key → b = a ∨ b = mate a := by
  induction h with
  | empty => simp
  | stitch p q d _ hf ih =>
    have split (u) (hu : u ∈ p ++ d :: mate d :: q) :
        u ∈ p ++ q ∨ u = d ∨ u = mate d := by
      simp only [List.mem_append,List.mem_cons] at hu ⊢
      tauto
    intro a ha b hb he
    rcases split a ha with h₁|rfl|rfl <;> rcases split b hb with h₂|rfl|rfl
    · exact ih _ h₁ _ h₂ he
    · exact ((hf _ h₁).ne he).elim
    · exact ((hf _ h₁).ne he).elim
    · exact ((hf _ h₂).ne he.symm).elim
    · exact .inl rfl
    · exact .inr rfl
    · exact ((hf _ h₂).ne he.symm).elim
    · exact .inr (mate_mate _).symm
    exact .inl rfl

end Sewing
end IU1077.Cap.Development.Incidence
