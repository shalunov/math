import IU1077CertifiedExcursion
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

variable {D} {a b c : D.Address} {m : ℕ} {q r' : Fin (2*m+1) → D.Occ}

theorem ExcursionTo.unique (h : D.ExcursionTo a c m q) (g : D.ExcursionTo a c m r') :
    q = r' := by
  funext p
  have hp := p.isLt
  by_cases last : p.val = 2*m
  · have eq : p = Fin.last (2*m) := Fin.ext last
    rw [eq,h.2.2.1,g.2.2.1]
  have lt : p.val / 2 < m := by omega
  by_cases even : p.val % 2 = 0
  · have eq : p = ⟨2*(p.val/2),by omega⟩ := Fin.ext (by dsimp; omega)
    exact (congrArg q eq).trans (((h.even _ lt).trans (g.even _ lt).symm).trans
      (congrArg r' eq.symm))
  have eq : p = ⟨2*(p.val/2)+1,by omega⟩ := Fin.ext (by dsimp; omega)
  exact (congrArg q eq).trans (((h.odd _ lt).trans (g.odd _ lt).symm).trans
    (congrArg r' eq.symm))

theorem ExcursionTo.cut (h : D.ExcursionTo a c m q) (k : ℕ) (hk : k < m) :
    D.normalBefore (q ⟨2*k+1,by omega⟩) = D.normalBefore (q ⟨2*(k+1),by omega⟩) := by
  obtain ⟨ht,hb,he⟩ := h.2.2.2 k hk
  rw [ht]
  by_cases lt : k+1 < m
  · exact (D.turn_bank (hb lt)).2.2.2.1
  have eq : k+1 = m := by omega
  have endIdx : (⟨2*(k+1),by omega⟩ : Fin (2*m+1)) = Fin.last (2*m) :=
    Fin.ext (by simp only [Fin.val_last]; omega)
  rw [endIdx,h.2.2.1]
  exact (D.turn_free (he eq)).2.2.2.1

theorem ExcursionTo.adjacent (h : D.ExcursionTo a c m q)
    (p t : Fin (2*m+1)) (e : t.val = p.val+1) : D.OccurrenceMove (q p) (q t) := by
  have ht := t.isLt
  let k := p.val / 2
  have hk : k < m := by unfold k; omega
  by_cases even : p.val % 2 = 0
  · have ep : p = ⟨2*k,by omega⟩ := Fin.ext (by dsimp [k]; omega)
    have et : t = ⟨2*k+1,by omega⟩ := Fin.ext (by dsimp [k]; omega)
    rw [ep,et,(h.2.2.2 k hk).1]
    exact .turn _
  have ep : p = ⟨2*k+1,by omega⟩ := Fin.ext (by dsimp [k]; omega)
  have et : t = ⟨2*(k+1),by omega⟩ := Fin.ext (by dsimp [k]; omega)
  rw [ep,et]
  exact .same (h.cut k hk)

variable (D)

theorem firstHit_excursion_iff (a c : D.Address) (m : ℕ) :
    D.FirstHit a c m ↔ ∃! q : Fin (2*m+1) → D.Occ, D.ExcursionTo a c m q := by
  constructor
  · intro h
    obtain ⟨rfl,rfl⟩ := (D.firstHit_iff _ _ _).mp h
    exact ⟨D.itinerary a,D.itinerary_certified a,
      fun _ he => he.unique (D.itinerary_certified a)⟩
  rintro ⟨_,h,_⟩
  exact h.hit

/-- With the final address supplied, undo sigma to test the free exit. -/
def CertifiedExcursion (a b : D.Address) (m : ℕ) (q : Fin (2*m+1) → D.Occ) : Prop :=
  D.ExcursionTo a (D.sigma.symm b) m q

theorem excursion_iff (a b : D.Address) (m : ℕ) :
    (∃ q : Fin (2*m+1) → D.Occ, D.CertifiedExcursion a b m q) ↔
      b = D.rho a ∧ m = D.returnIndex a := by
  constructor
  · rintro ⟨q,h⟩
    obtain ⟨e,i⟩ := (D.firstHit_iff _ _ _).mp (ExcursionTo.hit h)
    refine ⟨?_,i⟩
    rw [D.rho_apply,← e,Equiv.apply_symm_apply]
  rintro ⟨rfl,rfl⟩
  refine ⟨D.itinerary a,?_⟩
  rw [CertifiedExcursion,D.rho_apply,Equiv.symm_apply_apply]
  exact D.itinerary_certified a

theorem certified_iff (a b : D.Address) (m : ℕ) :
    (∃! q : Fin (2*m+1) → D.Occ, D.CertifiedExcursion a b m q) ↔
      b = D.rho a ∧ m = D.returnIndex a := by
  rw [← D.excursion_iff]
  constructor
  · exact ExistsUnique.exists
  rintro ⟨q,h⟩
  exact ⟨q,h,fun _ he => ExcursionTo.unique he h⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
