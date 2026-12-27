import IU1077BankPositions
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- Opposite traversals of one stem position in a specified indexed face. -/
def BankStep (i j : D.Occ) :=
  ∃ (u : D.Face) (t : D.Along u),
    (i = D.frontPos u t ∧ j = D.rearPos u t) ∨
    (i = D.rearPos u t ∧ j = D.frontPos u t)

def StemOcc (i : D.Occ) :=
  ∃ (u : D.Face) (t : D.Along u), i = D.frontPos u t ∨ i = D.rearPos u t

def FreeOcc (i : D.Occ) := ∀ j, ¬ D.BankStep i j

theorem bank_domain (i : D.Occ) : (∃ j, D.BankStep i j) ↔ D.StemOcc i := by
  constructor
  · rintro ⟨j,u,t,⟨h,_⟩|⟨h,_⟩⟩
    · exact ⟨u,t,.inl h⟩
    exact ⟨u,t,.inr h⟩
  rintro ⟨u,t,h|h⟩
  · exact ⟨_,u,t,.inl ⟨h,rfl⟩⟩
  exact ⟨_,u,t,.inr ⟨h,rfl⟩⟩

theorem front_before_rear (u : D.Face) (t : D.Along u) : D.frontPos u t < D.rearPos u t := by
  have ht : t.val < D.stemWidth u := t.isLt
  rw [Fin.lt_def,D.front_val,D.rear_val]
  omega

theorem separated {u v : D.Face} (h : u < v) (t : D.Along u) (s : D.Along v) :
    D.rearPos u t < D.frontPos v s := by
  have h' := D.block_before h
  rw [D.block_size] at h'
  have ht : t.val < D.stemWidth u := t.isLt
  rw [Fin.lt_def,D.rear_val,D.front_val]
  omega

theorem nested (u : D.Face) (t s : D.Along u) (h : D.frontPos u t < D.frontPos u s) :
    D.rearPos u s < D.rearPos u t := by
  rw [Fin.lt_def,D.front_val,D.front_val] at h
  have hs : s.val < D.stemWidth u := s.isLt
  rw [Fin.lt_def,D.rear_val,D.rear_val]
  omega

variable {D} {i j k l : D.Occ}

theorem BankStep.symm (e : D.BankStep i j) : D.BankStep j i := by
  obtain ⟨u,t,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := e
  · exact ⟨u,t,.inr ⟨rfl,rfl⟩⟩
  exact ⟨u,t,.inl ⟨rfl,rfl⟩⟩

theorem BankStep.ne (e : D.BankStep i j) : i ≠ j := by
  obtain ⟨u,t,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := e
  · exact (D.front_before_rear u t).ne
  exact (D.front_before_rear u t).ne.symm

theorem BankStep.ordered (e : D.BankStep i j) (lt : i < j) :
    ∃ (u : D.Face) (t : D.Along u), i = D.frontPos u t ∧ j = D.rearPos u t := by
  obtain ⟨u,t,h|⟨rfl,rfl⟩⟩ := e
  · exact ⟨u,t,h⟩
  exact (lt_asymm lt (D.front_before_rear u t)).elim

/-- The stored entry target is the mate of the rendered opposite bank port. -/
theorem BankStep.entry (e : D.BankStep i j) :
    (D.port i,some (mate (D.port j))) ∈ D.entries := by
  obtain ⟨u,t,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := e
  · rw [D.front_read,D.rear_read,mate_mate]
    exact front_entry (D.stem_bank u t)
  rw [D.front_read,D.rear_read]
  exact rear_entry (D.stem_bank u t)

theorem BankStep.unique (e : D.BankStep i j) (e' : D.BankStep i k) : j = k := by
  have eq := Option.some.inj (D.functional e.entry e'.entry)
  apply D.port_injective
  simpa only [mate_mate] using congrArg mate eq

theorem BankStep.reverses (e : D.BankStep i j) : D.reading j = D.reverseArrow (D.reading i) := by
  have weld (u : D.Face) (t : D.Along u) :
      D.arrow (D.frontPort u t) = D.arrow (D.rearPort u t) :=
    Quot.sound (Weld.parallel (D.stem_bank u t))
  obtain ⟨u,t,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := e
  · rw [reading,reading,D.front_read,D.rear_read,weld]; rfl
  rw [reading,reading,D.front_read,D.rear_read,weld]
  exact (D.reverse_reverse _).symm

variable (D)
theorem bank_noncrossing (i j k l : D.Occ) (ij : i < j) (jk : j < k) (kl : k < l) :
    ¬ (D.BankStep i k ∧ D.BankStep j l) := by
  rintro ⟨e,d⟩
  obtain ⟨u,t,rfl,rfl⟩ := e.ordered (ij.trans jk)
  obtain ⟨v,s,rfl,rfl⟩ := d.ordered (jk.trans kl)
  rcases lt_trichotomy u v with h|rfl|h
  · exact lt_asymm jk (D.separated h t s)
  · exact lt_asymm kl (D.nested u t s ij)
  exact lt_asymm (ij.trans (jk.trans kl)) (D.separated h s t)

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
