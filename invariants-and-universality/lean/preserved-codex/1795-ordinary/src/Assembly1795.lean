import OrdinaryOmission1795

/-!
# §17.9.5, ordinary endpoint and comparison

The two extension clients at the end have exactly the ordinary §17.9.4
join left open. They do not treat a Boolean truth value as a Lean proof.
-/
namespace IU179
open Cardinal TopologicalSpace Topology
open scoped Ordinal
universe u

variable {κ θ : Cardinal.{u}} {I : Type u} {H : I → Type u}
  [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]

/-- The literal ordered conjunction in the public client. In each clause,
one existential witness precedes the universal host quantifier. -/
def Guests1795 (H : I → Type u) [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    (θ : Cardinal.{u}) : Prop :=
    (∃ (B : Type u) (_g : NormedAddCommGroup B),
      CompleteSpace B ∧ MetrizableSpace B ∧ IsTopologicalAddGroup B ∧
      (∀ x : B, x + x = 0) ∧ WeightAtMost B θ ∧
      ∀ i, ¬ ∃ f : Multiplicative B →* H i, IsEmbedding f) ∧
    (∀ q : ℕ, q.Prime → ∃ (G : Type u) (_g : NormedAddCommGroup G),
      CompleteSpace G ∧ MetrizableSpace G ∧ IsTopologicalAddGroup G ∧
      AddMonoid.exponent G = q ∧ (∀ x : G, q • x = 0) ∧ WeightAtMost G θ ∧
      ∀ i, ¬ ∃ f : Multiplicative G →* H i, IsEmbedding f) ∧
    (∀ p : ℝ, 2 < p → ∃ (E : Type u) (_g : NormedAddCommGroup E) (_s : NormedSpace ℝ E),
      CompleteSpace E ∧ MetrizableSpace E ∧ IsTopologicalAddGroup E ∧
      (∃ s : Set E, Dense s ∧ #s ≤ θ) ∧ WeightAtMost E θ ∧
      (∀ x y : E, ‖(2 : ℝ)⁻¹ • (x + y)‖ ^ p + ‖(2 : ℝ)⁻¹ • (x - y)‖ ^ p ≤
        (‖x‖ ^ p + ‖y‖ ^ p) / 2) ∧ UniformConvexSpace E ∧
      ∀ i, ¬ ∃ f : Multiplicative E →* H i, IsEmbedding f)

theorem guests1795_iff : Guests1795 H θ ↔ OneGuest H θ := by
  constructor
  · exact fun h => ⟨h.2.1 2 Nat.prime_two,h.2⟩
  · intro h
    obtain ⟨G,g,c,m,t,_,kill,w,out⟩ := h.1
    exact ⟨⟨G,g,c,m,t,fun x => (two_nsmul x).symm.trans (kill x),w,out⟩,h.2⟩

/-- Failure of any conjunct entails an upper bound for one ordinary
face invariant throughout an entire arity. This theorem is independent
of all results about the forcing extensions. -/
theorem comparison1795 [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)]
    (hθ : ℵ₀ ≤ θ) (hc : κ = 𝔠) (hW : ∀ i, WeightAtMost (H i) κ)
    (hH : ∀ i, MetrizableSpace (H i) ∨ HasInvBase (H i)) (fail : ¬ Guests1795 H θ) :
    ∃ m : ℕ, ∀ X : Fin (m+2) → Type u, (∀ t, #(X t) ≤ θ) →
      Nonempty (∀ t, X t) → (IU1794.faceSystem (Axes X)).v κ ≤ ↑(#I) := by
  obtain ⟨b⟩ := colorBits hc
  exact hostComparison hθ b hW hH (mt guests1795_iff.mpr fail)

/-- The comparison also supplies the printed guest statement using just
the ordinary lower bound, without a bound on θ relative to κ. -/
theorem guestsOfComparison [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)]
    (hc : κ = 𝔠) (faces : FaceLower κ θ) (hI : #I < 2 ^ κ)
    (hW : ∀ i, WeightAtMost (H i) κ)
    (hH : ∀ i, MetrizableSpace (H i) ∨ HasInvBase (H i)) : Guests1795 H θ :=
  guests1795_iff.mpr (Classical.byContradiction fun bad =>
    hI.not_ge (hostCardinalLower hc faces hW hH bad))

/-- Ordinary comparison, quantitative omission and all three conclusions.
This quantifies over the actual host carriers and their topologies. -/
def Ordinary1795 (κ θ : Cardinal.{u}) : Prop :=
  ∀ {I : Type u} (H : I → Type u) [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)],
    (∀ i, WeightAtMost (H i) κ) → (∀ i, MetrizableSpace (H i) ∨ HasInvBase (H i)) →
    (¬ Guests1795 H θ → 2 ^ κ ≤ #I) ∧
    (#I < 2 ^ κ → FullOmission H κ θ ∧ Guests1795 H θ)

/-- Assembly on the actual ordinary face number. Keep the original
printed proof as the guest consumer. The stronger conclusion about the
whole complement of the host banks is proved independently. -/
theorem ordinary1795 (hc : κ = 𝔠) (faces : FaceNumbers κ θ) (ht : θ ≤ κ) :
    Ordinary1795 κ θ := by
  intro I H _ _ _ _ hW hH
  exact ⟨fun h => hostCardinalLower hc faces.lower hW hH (mt guests1795_iff.mpr h),
    fun hI => ⟨fullOmission hc ht faces hI hW hH,printedOfFaceNumbers hc faces H hI hW hH⟩⟩

/-- The same client can also accept ordinary system minima and the
ordinary equivalence of colors with bit streams in the working universe. -/
theorem ordinary1795OfSystem (b : IU1631.Color κ ≃ (ℕ → Bool))
    (h : SystemNumbers κ θ) (ht : θ ≤ κ) : Ordinary1795 κ θ :=
  ordinary1795 (continuum_iff_bits.mpr ⟨b⟩) (faceNumbers_iff_system.mpr h) ht

/-- Equivalent interface when only the ordinary lower-bound witness
with real outputs is supplied. Both inequalities for the minimum follow. -/
theorem ordinary1795OfTagged {R : Type u} (b : R ≃ (ℕ → Bool))
    (hr : #R = κ) (h : TaggedOmission κ θ R) (ht : θ ≤ κ) : Ordinary1795 κ θ := by
  obtain ⟨a⟩ : Nonempty (IU1631.Color κ ≃ R) := Cardinal.eq.mp
    ((mk_ord_toType κ).trans hr.symm)
  have hc := continuum_iff_bits.mpr ⟨a.trans b⟩
  intro I
  exact ordinary1795 hc ((faceNumbers_iff_tagged
    (aleph0_le_continuum.trans_eq hc.symm) ht hr).mpr h) ht (I := I)

/-- The first extension has these ordinary cardinal parameters.
The §17.9.4 interface must be supplied in this same universe. -/
theorem jump1795OfOrdinary (hc : (ℵ_ (ω_ 1) : Cardinal.{u}) = 𝔠)
    (faces : FaceNumbers.{u} (ℵ_ (ω_ 1)) (ℵ_ ω)) :
    Ordinary1795.{u} (ℵ_ (ω_ 1)) (ℵ_ ω) :=
  ordinary1795 hc faces (aleph_lt_aleph.mpr Ordinal.omega0_lt_omega_one).le

/-- For a general transfer extension Θ is the ground size-bound set
viewed in the extension. Its current cardinal is used throughout.
No claim of preservation of the ground beth cardinal is needed. -/
theorem transfer1795OfOrdinary (Θ : Type u) (ht : #Θ < κ)
    (hc : κ = 𝔠) (faces : FaceNumbers κ (#Θ)) :
    Ordinary1795 κ (#Θ) :=
  ordinary1795 hc faces ht.le

end IU179
