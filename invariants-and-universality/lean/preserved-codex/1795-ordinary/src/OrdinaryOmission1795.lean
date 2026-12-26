import HostComparison1795

/-! An ordinary, quantitative omission certificate for the very same hosts.
Every arity has a full-size bank of alternatives, and *every* sequence of
choices works for all norm records, simultaneously for every exponent. -/
noncomputable section
namespace IU179
open Cardinal IU1631 IU1794 InvariantsUniversality.MissingColors TopologicalSpace
universe u
variable {κ θ : Cardinal.{u}} {I : Type u} {H : I → Type u}
  [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]

/-- These are the public test decoders, one for each host. -/
def alternatives (B : ∀ i, Tests (H i) κ) (e : ∀ i, (B i).Label ↪ κ.out)
    {n : ℕ} (X : Fin n → Type u) :=
  Unseen X (fun i => (B i).decoder (e i) n)

def FullOmission (H : I → Type u) [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    (κ θ : Cardinal.{u}) : Prop :=
  ∃ (B : ∀ i, Tests (H i) κ) (e : ∀ i, (B i).Label ↪ κ.out)
      (X : ∀ m : ℕ, Fin (m+2) → Type u),
    (∀ m t, #(X m t) ≤ θ) ∧
    (∀ m, ExactDecoderNumber (k := κ) (dropFace (Axes (X m))) (2 ^ κ)) ∧
    (∀ m, #(alternatives B e (X m)) = 2 ^ κ) ∧
    ∀ A : ∀ m, alternatives B e (X m),
      let T : Tables.{u} := ⟨X,fun m => (A m).val⟩
      #T.Coord ≤ θ ∧ Nonempty T.Coord ∧ Blocked B T ∧
      ∀ {E : Type u} [NormedAddCommGroup E] {p : ℝ}, 2 < p →
        ∀ v : T.Coord → E, Records T p v → ∀ i, Omits (H i) E

theorem allChoicesBlocked (B : ∀ i, Tests (H i) κ) (e : ∀ i, (B i).Label ↪ κ.out)
    (b : Color κ ≃ (ℕ → Bool)) (X : ∀ m : ℕ, Fin (m+2) → Type u)
    (A : ∀ m, alternatives B e (X m)) :
    Blocked B ⟨X,fun m => (A m).val⟩ := by
  obtain ⟨r⟩ := colorLabels κ
  let conversion := fun m => unreadEquiv (X := X m) b r (fun i => (B i).decoder (e i) (m+2))
  let a := fun m => (conversion m).symm (A m)
  have eqn : (fun m => bitTable b (a m).val) = fun m => (A m).val := by
    funext m
    exact congrArg Subtype.val ((conversion m).apply_symm_apply (A m))
  have h := blockedOfCounterexamples B e b r X (fun m => (a m).val) (fun m => (a m).property)
  rw [eqn] at h
  exact h

section
variable [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)]

theorem fullOmission (hc : κ = 𝔠) (ht : θ ≤ κ) (faces : FaceNumbers κ θ)
    (hI : #I < 2 ^ κ) (hW : ∀ i, WeightAtMost (H i) κ)
    (hH : ∀ i, MetrizableSpace (H i) ∨ HasInvBase (H i)) :
    FullOmission H κ θ := by
  obtain ⟨b⟩ := colorBits hc
  have hk := aleph0_le_continuum.trans_eq hc.symm
  have hw : κ ^ ℵ₀ = κ := by rw [hc, continuum_power_aleph0]
  let B := fun i => (hasTests hw (hW i) (hH i)).some
  let e := fun i => (injectInto ((B i).labelCard hk hw)).some
  choose X hx ex many using fun m : ℕ => faces.many hc ht (by omega : 2 ≤ m+2)
  refine ⟨B,e,X,hx,ex,fun m => many m I hI _,fun A => ?_⟩
  let T : Tables.{u} := ⟨X,fun m => (A m).val⟩
  have bl : Blocked B T := allChoicesBlocked B e b X A
  obtain ⟨x⟩ := FaceBoundAt.populated (ex 0).2 hk
  exact ⟨T.card (faces.lower.infiniteBound hc) hx,⟨T.point 0 0 x 0⟩,bl,
    fun hp _ hv => blocksEmbedding bl hp hv⟩

end

/-- The full-size sets of alternatives are inhabited. Pick once, before
any choice of exponent. This conclusion concerns the actual completed guests. -/
theorem FullOmission.guests (h : FullOmission H κ θ) (hθ : ℵ₀ ≤ θ) : OneGuest H θ := by
  obtain ⟨B,e,X,_,_,card,ok⟩ := h
  have inhabited (m : ℕ) : Nonempty (alternatives B e (X m)) :=
    mk_ne_zero_iff.mp ((card m).trans_ne (zero_le.trans_lt (cantor κ)).ne')
  let A := fun m => (inhabited m).some
  let T : Tables.{u} := ⟨X,fun m => (A m).val⟩
  obtain ⟨size,ne,_,avoid⟩ := ok A
  have qg (q : ℕ) (hq : q.Prime) := primeGuestOfTables H hθ T size ne q hq
    (avoid (by norm_num : (2:ℝ) < 4))
  exact ⟨qg 2 Nat.prime_two,qg,fun p hp => banachGuestOfTables H hθ T size p hp (avoid hp)⟩

end IU179
