import IU1077ExcursionUnique
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

theorem certified_word_iff (a b : D.Address) (m : ℕ) :
    (∃ q : Fin (2*m+1) → D.Occ, D.CertifiedExcursion a b m q) ↔
      ∃ c : D.Address, ∃ w : List (Hue × D.Occ), ∃ n : ℕ,
        D.Follows (D.site a) w (D.site c) ∧ w.map Prod.fst = colours n ∧
        w.length = 2*n+1 ∧ m = n+1 ∧ b = D.sigma c := by
  constructor
  · rintro ⟨q,h⟩
    obtain ⟨w,n,p,hc,l,e⟩ := (D.firstHit_word_iff _ _ _).mp (ExcursionTo.hit h)
    exact ⟨_,w,n,p,hc,l,e,(D.sigma.apply_symm_apply b).symm⟩
  rintro ⟨c,w,n,p,hc,l,e,rfl⟩
  have h := (D.firstHit_word_iff a c m).mpr ⟨w,n,p,hc,l,e⟩
  obtain ⟨q,hq,_⟩ := (D.firstHit_excursion_iff _ _ _).mp h
  exact ⟨q,by rw [CertifiedExcursion,Equiv.symm_apply_apply]; exact hq⟩

variable {D} {a b : D.Address} {m : ℕ} {q : Fin (2*m+1) → D.Occ}

theorem CertifiedExcursion.prefix (h : D.CertifiedExcursion a b m q)
    (k : ℕ) (hk : k < 2*m+1) :
    Relation.ReflTransGen D.OccurrenceMove (D.site a) (q ⟨k,hk⟩) := by
  induction k with
  | zero =>
    change Relation.ReflTransGen D.OccurrenceMove (D.site a) (q 0)
    rw [h.2.1]
  | succ k ih =>
    exact .tail (ih (by omega)) (ExcursionTo.adjacent h _ _ rfl)

theorem CertifiedExcursion.read (h : D.CertifiedExcursion a b m q) :
    q 0 = D.site a ∧ q (Fin.last (2*m)) = D.site b ∧
    (∀ i j : Fin (2*m+1), j.val = i.val+1 → D.OccurrenceMove (q i) (q j)) ∧
    Relation.ReflTransGen D.OccurrenceMove (D.site a) (D.site b) ∧
    D.FirstHit a (D.sigma.symm b) m ∧ b = D.rho a ∧ m = D.returnIndex a := by
  have last : q (Fin.last (2*m)) = D.site b :=
    h.2.2.1.trans (congrArg D.site (D.sigma.apply_symm_apply b))
  refine ⟨h.2.1,last,ExcursionTo.adjacent h,?_,ExcursionTo.hit h,
    (D.excursion_iff a b m).mp ⟨q,h⟩⟩
  rw [← last]
  exact h.prefix _ (Nat.lt_succ_self _)

variable (D)

theorem canonical_excursion (a : D.Address) :
    D.CertifiedExcursion a (D.rho a) (D.returnIndex a) (D.itinerary a) := by
  rw [CertifiedExcursion,D.rho_apply,Equiv.symm_apply_apply]
  exact D.itinerary_certified a

theorem excursion_unique (a : D.Address) (q : Fin (2 * D.returnIndex a + 1) → D.Occ) :
    D.CertifiedExcursion a (D.rho a) (D.returnIndex a) q ↔ q = D.itinerary a := by
  constructor
  · exact fun h => ExcursionTo.unique h (D.canonical_excursion a)
  rintro rfl
  exact D.canonical_excursion a

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
