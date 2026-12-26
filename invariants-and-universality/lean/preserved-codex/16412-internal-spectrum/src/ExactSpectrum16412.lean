import DerivedProfile16412

/-!
§16.4.12, Exact spectrum in the Cohen model.
The parameter is precisely the model of §16.4.10. All powers, ordinal
comparisons, lists, groups, and embeddings are interpreted in that model.
-/
set_option autoImplicit false
set_option warningAsError true
universe u
namespace IU16410.Spectrum
open ZFCModel

def ExactAt (N : ZFCModel.{u}) (l q : N.obj) : Prop :=
  Minimum (unrestricted N) l N.K q ∧
    ∀ p, Prime N p → Minimum (literalGuests N p) l N.K q

theorem exact_at {M : ZFCModel.{u}} {l q} (h : SpectrumAt M l q) : ExactAt M l q := by
  refine ⟨h.1,?_⟩
  intro p hp
  rw [← restricted_eq M p]
  exact h.2 p hp

theorem value_iff {M : ZFCModel.{u}} {l a b} (h : ExactAt M l a) :
    (Minimum (unrestricted M) l M.K b ↔ b = a) ∧
    ∀ p, Prime M p → (Minimum (literalGuests M p) l M.K b ↔ b = a) :=
  ⟨⟨fun m => minimum_unique m h.1,fun e => e.symm ▸ h.1⟩,
    fun p hp => ⟨fun m => minimum_unique m (h.2 p hp),fun e => e.symm ▸ h.2 p hp⟩⟩

def ExactSpectrum (N : ZFCModel.{u}) : Prop :=
  ∃ b, N.Next N.K b ∧ ∀ l, N.InfiniteCard l → N.sub l N.K →
    (N.sub l N.omegaOne ∨ N.sub N.omegaTwo l) ∧
    (N.sub l N.omegaOne → ExactAt N l N.one) ∧
    (N.sub N.omegaTwo l → N.Equinum (N.power l) b ∧ ExactAt N l b)

theorem exhaustive {M : ZFCModel.{u}} {l} (hl : M.InfiniteCard l) :
    M.sub l M.omegaOne ∨ M.sub M.omegaTwo l := by
  rcases ord_compare (M := M) M.laws.omegaOne_spec.1.1 hl.1.1 with h|h
  · exact .inl h
  · right
    rcases M.laws.omegaTwo_spec.2.2 _ hl.1 h with e|e
    · rw [e]
      exact fun _ hx => hx
    · exact hl.1.1.1 _ e

/-- Minimal use of the previous corollary. Its omission applies to
exact lists and exact sizes. Reindexing and both upper bounds are proved here. -/
theorem of_omission (E : CohenExtension.{u}) (hm : DiscreteOmission E.extension) :
    ExactSpectrum E.extension := by
  obtain ⟨b,hb,_⟩ := successor_bound E
  exact ⟨b,hb,fun _ hi hle => ⟨exhaustive (M := E.extension) hi,
    fun small => exact_at (small_spectrum (M := E.extension) (extension_continuum E) hi small),
    fun large => ⟨powers_large E hi hle large hb,exact_at (large_spectrum E hm hb hi hle large)⟩⟩⟩

/-- The entire printed statement in the extension of Corollary 16.4.10.
The sole context beyond the extension itself is the published contrast on it. -/
theorem printed_16412 (E : CohenExtension.{u}) (model : Contrast E) :
    ExactSpectrum E.extension :=
  of_omission E model.extensionOmission.2.2.2.2

/-- Direct specialization to the same generated pair, independent of the
positive metric half of the contrast. -/
theorem from_pair (X : GenericPair.{u}) (raw : X.relationNames) (g : X.ground.GCH)
    (central : CentralOmission X.extension) :
    ExactSpectrum (X.cohen raw g).extension :=
  of_omission (X.cohen raw g)
    (omission_exact (negativeSources_of_central _ central) (X.fixed_continuum raw g))

/-- The actual supplied generic filter is retained in the membership statement. -/
theorem from_filter (realize : ExtensionRealization)
    (V : ZFCModel.{0}) (cnt : CountableModel V) (g : V.GCH) (F : GenericFilter V) :
    ∃ (X : GenericPair.{0}) (e : V = X.ground) (r : X.relationNames) (hg : X.ground.GCH),
      (∀ p, F.holds p ↔ X.extension.mem (X.includeGround (e ▸ p)) X.generic) ∧
      (CentralOmission X.extension → ExactSpectrum (X.cohen r hg).extension) := by
  obtain ⟨X,e,hit,r⟩ := realize V cnt g F
  have hg : X.ground.GCH := e ▸ g
  exact ⟨X,e,r,hg,hit,from_pair X r hg⟩

end IU16410.Spectrum
