import BitTables1795

/-! Ordinary host comparison. A single arity works for every permitted
choice of nonempty axes at that arity. The decoder bank is independent
of the choice of axes, and has exactly the original host index set. -/
noncomputable section
namespace IU179
open Cardinal IU1631 IU1794 InvariantsUniversality.MissingColors TopologicalSpace
universe u
variable {κ θ : Cardinal.{u}} {I : Type u} {H : I → Type u}
  [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]

/-- Decoders indexed by the hosts, using the public ordered-product tests. -/
def bank (B : ∀ i, Tests (H i) κ) (e : ∀ i, (B i).Label ↪ κ.out)
    (b : Color κ ≃ (ℕ → Bool)) (r : Color κ ≃ κ.out) (n : ℕ) (i : I) :=
  liftDecoder b r ((B i).decoder (e i) n)

/-- Any sequence of counterexamples to the specific banks for this
list works, even if other lists of the same cardinality cover. -/
theorem blockedOfCounterexamples (B : ∀ i, Tests (H i) κ) (e : ∀ i, (B i).Label ↪ κ.out)
    (b : Color κ ≃ (ℕ → Bool)) (r : Color κ ≃ κ.out)
    (X : ∀ m : ℕ, Fin (m+2) → Type u)
    (A : ∀ m, Tuple (Axes (X m)) → Color κ)
    (miss : ∀ m i, ¬ ReadsFaces (Axes (X m)) κ (bank B e b r (m+2) i) (A m)) :
    Blocked B ⟨X, fun m => bitTable b (A m)⟩ := by
  intro m i j L h
  apply miss m i
  apply (reads_lift_iff b r _ _).mpr
  exact ⟨fun t y => e i ⟨j,L t y⟩,
    fun x => ((B i).decode (e i) (by omega : 0 < m+2) j
      (fun t => L t (erase x t))).trans (h x)⟩

/-- No assumption on face numbers, on list size, or on the existence
of any forcing extension. Failure in just one guest class suffices. -/
theorem bankCoversOfFailure (hθ : ℵ₀ ≤ θ) (B : ∀ i, Tests (H i) κ)
    (e : ∀ i, (B i).Label ↪ κ.out) (b : Color κ ≃ (ℕ → Bool)) (r : Color κ ≃ κ.out)
    (failure : ¬ OneGuest H θ) :
    ∃ m : ℕ, ∀ X : Fin (m+2) → Type u, (∀ t, #(X t) ≤ θ) →
      Nonempty (∀ t, X t) → Covers (dropFace (Axes X)) (bank B e b r (m+2)) := by
  classical
  by_contra! bad
  choose X hx populated uncov using bad
  have existsA (m : ℕ) : ∃ A : Tuple (Axes (X m)) → Color κ,
      ∀ i, ¬ ReadsFaces (Axes (X m)) κ (bank B e b r (m+2) i) A := by
    have hm := uncov m
    unfold Covers at hm
    push Not at hm
    obtain ⟨A,ha⟩ := hm
    exact ⟨A,fun i h => ha i (reads_iff.mp h)⟩
  choose A miss using existsA
  let T : Tables.{u} := ⟨X,fun m => bitTable b (A m)⟩
  have blocked : Blocked B T := blockedOfCounterexamples B e b r X A miss
  have size : #T.Coord ≤ θ := T.card hθ hx
  have ne : Nonempty T.Coord := ⟨T.point 0 0 (populated 0).some 0⟩
  have prime (q : ℕ) (hq : q.Prime) : PrimeGuest H θ q :=
    primeGuestOfTables H hθ T size ne q hq
      (fun _ hv => blocksEmbedding blocked (by norm_num : (2:ℝ) < 4) hv)
  exact failure ⟨prime 2 Nat.prime_two,prime,fun p hp =>
    banachGuestOfTables H hθ T size p hp (fun _ hv => blocksEmbedding blocked hp hv)⟩

theorem v_le_of_cover {S : Type u} [Nonempty S] {X : S → Type u}
    {D : I → (S → Color κ) → Color κ} (h : Covers (dropFace X) D) :
    (faceSystem X).v κ ≤ ↑(#I) := by
  have g := System.reindex ((cover_iff X D).mpr h) rfl
  have ht : (faceSystem X).v κ ≠ ⊤ :=
    fun he => System.impossible_iff.mp (System.v_top.mp he) ⟨#I,g⟩
  obtain ⟨ν,hν⟩ := WithTop.ne_top_iff_exists.mp ht
  rw [← hν, WithTop.coe_le_coe]
  exact le_of_not_gt fun lt => (System.v_spec hν.symm).2 _ (ord_lt_ord.mpr lt) g

variable [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)]

/-- A direct comparison of the face invariant with the ordinary host
family. Even its continuum input can be supplied by a bit equivalence. -/
theorem hostComparison (hθ : ℵ₀ ≤ θ) (b : Color κ ≃ (ℕ → Bool))
    (hW : ∀ i, WeightAtMost (H i) κ)
    (hH : ∀ i, MetrizableSpace (H i) ∨ HasInvBase (H i))
    (failure : ¬ OneGuest H θ) :
    ∃ m : ℕ, ∀ X : Fin (m+2) → Type u, (∀ t, #(X t) ≤ θ) →
      Nonempty (∀ t, X t) → (faceSystem (Axes X)).v κ ≤ ↑(#I) := by
  have hc := continuum_iff_bits.mpr ⟨b⟩
  have hk := aleph0_le_continuum.trans_eq hc.symm
  have hw : κ ^ ℵ₀ = κ := by rw [hc, continuum_power_aleph0]
  let B := fun i => (hasTests hw (hW i) (hH i)).some
  let e := fun i => (injectInto ((B i).labelCard hk hw)).some
  obtain ⟨r⟩ := colorLabels κ
  obtain ⟨m,hm⟩ := bankCoversOfFailure hθ B e b r failure
  exact ⟨m,fun X hx ne => v_le_of_cover (hm X hx ne)⟩

/-- At an exact lower-bound witness, tuples exist even for the empty host list. -/
theorem FaceBoundAt.populated {n : ℕ} {X : Fin n → Type u}
    (h : FaceBoundAt κ (Axes X)) (hk : ℵ₀ ≤ κ) : Nonempty (∀ i, X i) := by
  by_contra no
  have u := h PUnit.{u+1} (fun _ _ => zeroColor hk)
    (fun _ => ⟨PUnit.unit,fun _ _ => zeroColor hk,
      fun x => (no ⟨fun i => x (ULift.up i)⟩).elim⟩)
  rw [mk_punit] at u
  exact (cantor κ).not_ge (u.trans (one_le_aleph0.trans hk))

/-- A lower bound holds even if some tables cannot be read individually.
No upper bound on the axes is needed for this direction. -/
theorem FaceBoundAt.le_v {S : Type u} [Nonempty S] {X : S → Type u}
    (h : FaceBoundAt κ X) : ↑(2 ^ κ : Cardinal.{u}) ≤ (faceSystem X).v κ := by
  by_cases ht : (faceSystem X).v κ = ⊤
  · exact ht.symm ▸ le_top
  obtain ⟨ν,hν⟩ := WithTop.ne_top_iff_exists.mp ht
  obtain ⟨L,c⟩ := (System.v_spec hν.symm).1
  have hv := h ν.ord.ToType (fun j => L j PUnit.unit) ((cover_iff X _).mp c)
  rw [← hν, WithTop.coe_le_coe]
  exact hv.trans_eq (mk_ord_toType ν)

/-- A family that is universal for any one of the printed classes
must meet the face lower bound. No restriction on its size is assumed. -/
theorem hostCardinalLower (hc : κ = 𝔠) (faces : FaceLower κ θ)
    (hW : ∀ i, WeightAtMost (H i) κ)
    (hH : ∀ i, MetrizableSpace (H i) ∨ HasInvBase (H i))
    (failure : ¬ OneGuest H θ) : 2 ^ κ ≤ #I := by
  obtain ⟨b⟩ := colorBits hc
  obtain ⟨m,hm⟩ := hostComparison (faces.infiniteBound hc) b hW hH failure
  obtain ⟨X,hx,bound⟩ := (faces.missing hc).axes hc (by omega : 2 ≤ m+2)
  have pop := bound.populated (aleph0_le_continuum.trans_eq hc.symm)
  exact WithTop.coe_le_coe.mp (bound.le_v.trans (hm X hx pop))

end IU179
