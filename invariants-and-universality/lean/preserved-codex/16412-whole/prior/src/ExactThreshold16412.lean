import ExactSpectrum16412

/-! The lower bound for restricted guests at the threshold recovers the
exact-list omission of the preceding corollary. Adjoin one host to an internal
family to remove every possible guest below the threshold. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3400000
namespace IU16410.Spectrum
open ZFCModel
universe u

variable {M : ZFCModel.{u}} {G H : GroupCode M} {a b : M.obj}

theorem append_group (A : HostList M) (H : GroupCode M) :
    ∃ B : HostList M, B.index = M.adjoin A.index A.index ∧ B.entry A.index = H ∧
      ∀ i, M.mem i A.index → B.entry i = A.entry i := by
  classical
  obtain ⟨f,Y,hf,read⟩ := A.graph
  let X := M.adjoin A.index A.index
  let Z := M.adjoin Y H.code
  let entry (i : M.obj) := if i = A.index then H else A.entry i
  obtain ⟨r,hr⟩ := M.relate X Z (push f (push A.index (M.env H.code)))
    (fun s => M.atPair (s 2) (s 0) (s 1) ∨ (s 0 = s 3 ∧ s 1 = s 4)) (by sets16410)
  change M.Rel X Z r (fun i z => M.atPair f i z ∨ (i = A.index ∧ z = H.code)) at hr
  obtain ⟨q,hq,selected⟩ := select hr (by
    intro i hi
    rcases (M.adjoin_iff _ _ _).mp hi with h|h
    · exact ⟨_,(M.adjoin_iff _ _ _).mpr (.inl (hf.2 _ h).1),.inl (hf.2 _ h).2⟩
    · exact ⟨H.code,(M.adjoin_iff _ _ _).mpr (.inr rfl),.inr ⟨h,rfl⟩⟩)
  have ne (i) (hi : M.mem i A.index) : i ≠ A.index :=
    fun e => not_self M _ (e ▸ hi)
  have old (i) (hi : M.mem i A.index) : entry i = A.entry i := ite_eq_right (ne i hi)
  have fresh : entry A.index = H := ite_eq_left rfl
  have graph (i) (hi : M.mem i X) : M.app q i = (entry i).code := by
    rcases selected _ hi with e|⟨rfl,e⟩
    · have h := (pair_domain hf e).1
      rw [old _ h,← read _ h,map_at hf e]
    · rw [fresh,e]
  exact ⟨⟨X,entry,q,Z,hq,graph⟩,rfl,fresh,old⟩

theorem omegaTwo_infinite (N : ZFCModel.{u}) : N.InfiniteCard N.omegaTwo :=
  ⟨N.laws.omegaTwo_spec.1,.inr (N.laws.omegaTwo_spec.1.1.1 _ N.laws.omegaTwo_spec.2.1 _
    N.laws.omegaOne_spec.2.1)⟩

theorem split_size (h : M.AtMost a M.omegaTwo) :
    M.AtMost a M.omegaOne ∨ M.Equinum a M.omegaTwo := by
  by_cases rev : M.AtMost M.omegaTwo a
  · exact .inr (antisymm (M := M) h rev)
  · exact .inl (below_next (M := M) M.laws.omegaTwo_spec rev)

theorem witness_at_threshold {p} (hb : M.Next M.K b)
    (least : Minimum (literalGuests M p) M.omegaTwo M.K b)
    (hH : H.carrier = M.K)
    (univ : ∀ G : GroupCode M, M.AtMost G.carrier M.omegaOne → ∃ f, Embedding G H f)
    (A : HostList M) (ha : ExactList A M.K) :
    ∃ S : GroupCode M, S.Profile M.omegaTwo p ∧ Avoids S A := by
  obtain ⟨B,hB,fresh,old⟩ := append_group A H
  have bound : M.AtMost B.index M.K := by
    rw [hB]
    exact union_bound (M := M) M.laws.K_spec.1 (small_of_equinum (M := M) ha.1)
      (singleton_bound (M := M) M.laws.K_spec.1 A.index)
  have bad : ¬ Covers (literalGuests M p) M.omegaTwo M.K B := fun c =>
    smaller (M := M) hb.1 hb.2.1 (trans (M := M) (least.2.2 B c) bound)
  apply Classical.byContradiction
  intro no
  apply bad
  constructor
  · intro i hi
    rw [hB] at hi
    rcases (M.adjoin_iff _ _ _).mp hi with h|rfl
    · rw [old _ h]
      exact ha.2 _ h
    · rw [fresh,hH]
      exact antisymm (M := M) (M.refl_bound _) (M.refl_bound _)
  · intro S hs shape
    rcases split_size (M := M) hs with h|h
    · refine ⟨A.index,?_,?_⟩
      · rw [hB]
        exact (M.adjoin_iff _ _ _).mpr (.inr rfl)
      · rw [fresh]
        exact univ S h
    · rw [← restricted_eq M p] at shape
      obtain ⟨θ,hθ⟩ := shape
      have profile : S.Profile M.omegaTwo p :=
        ⟨h,hθ.locallyFinite,hθ.classAndDerived,hθ.exponent⟩
      apply Classical.byContradiction
      intro miss
      apply no
      refine ⟨S,profile,?_⟩
      intro i hi emb
      apply miss
      refine ⟨i,?_,?_⟩
      · rw [hB]
        exact (M.adjoin_iff _ _ _).mpr (.inl hi)
      · rw [old _ hi]
        exact emb

theorem discrete_of_spectrum (E : CohenExtension.{u}) (h : ExactSpectrum E.extension) :
    DiscreteOmission E.extension := by
  let N := E.extension
  obtain ⟨b,hb,atL⟩ := h
  have exactTwo := ((atL _ (omegaTwo_infinite N) (N.laws.K_spec.1.1.1.1 _ (two_lt_K N))).2.2
    (fun _ hx => hx)).2
  obtain ⟨H,hH,u⟩ := one_universal (M := N) (extension_continuum E)
  intro p hp A ha
  obtain ⟨S,profile,avoids⟩ := witness_at_threshold (M := N) (H := H) hb
    (exactTwo.2 _ hp) hH u A ha
  exact ⟨S,profile,discreteSIN S,avoids⟩

theorem spectrum_iff_discrete (E : CohenExtension.{u}) :
    ExactSpectrum E.extension ↔ DiscreteOmission E.extension :=
  ⟨discrete_of_spectrum E,of_omission E⟩

theorem spectrum_iff_corollary (E : CohenExtension.{u}) :
    ExactSpectrum E.extension ↔ ContinuumOmission E.extension :=
  ⟨fun h => ⟨E.extension.laws.K_spec,extension_continuum E,E.extension.fixed_cof,
      two_lt_K E.extension,discrete_of_spectrum E h⟩,fun h => of_omission E h.2.2.2.2⟩

end IU16410.Spectrum
