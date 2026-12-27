import BitArray1795

/-! An actual ordinal array of the public ordered-product host tests.
The row comparison retains every simultaneous assignment of face labels. -/
noncomputable section
namespace IU1795.Full
open Cardinal EastonBV EastonBV.Name EastonBV.SetFormula IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Full
universe u
variable {Ω X Y Z I : Type u} {κ θ q : Cardinal.{u}} {w : Ω}
variable {B : Type u} [CompleteBooleanAlgebra B] {n : ℕ} {H : I → Type u}
  [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]

def streams (v : N.{u} ≃ ℕ) : (ℕ → Bool) ≃ Bits.{u} := by
  classical
  refine ⟨fun a => {j | a (v j) = true},fun s k => decide (v.symm k ∈ s),?_,?_⟩
  · intro a
    funext k
    simp
  · intro s
    ext k
    simp

def hostArray (B : Type u) [CompleteBooleanAlgebra B]
    (T : ∀ i, IU179.Tests (H i) κ) (c : ∀ i, (T i).Label ↪ κ.out)
    (j : (#I).ord.ToType ≃ I) (r : Color κ ≃ κ.out) (v : N.{u} ≃ ℕ)
    (u : Fin n ≃ Y) : BitArray B Y κ (#I).ord :=
  fun p t k => if (T (j p)).decoder (c (j p)) n (fun i => r (t (u i))) (v k)
    then ⊤ else ⊥

variable (T : ∀ i, IU179.Tests (H i) κ) (c : ∀ i, (T i).Label ↪ κ.out)
    (j : (#I).ord.ToType ≃ I) (r : Color κ ≃ κ.out) (v : N.{u} ≃ ℕ)

theorem hostMiss [Fintype Y] [Nontrivial Y] {X : Y → Type u}
    (h : OnAxes B κ θ X) (short : #I < 2 ^ κ) (u : Fin n ≃ Y) :
    ∃ A : Name B, continuum B κ ≤ mem A (tables B X) ⊓
      (row X κ (lengthName B (#I).ord) (arrayName (hostArray B T c j r v u)) A)ᶜ :=
  bitArrayMiss h (ord_lt_ord.mpr short) _

theorem testLookup (B : Type u) [CompleteBooleanAlgebra B]
    (hn : 0 < n) (u : Fin n ≃ Y) (p : (#I).ord.ToType) (key : (T (j p)).keys)
    (seq : Fin n → ℕ → (T (j p)).targets key) (k : N.{u}) :
    let arg := fun i : Y => r.symm (c (j p) ⟨key,seq (u.symm i)⟩)
    hostArray B T c j r v u p arg k =
      if (T (j p)).readBit key seq (v k) then ⊤ else ⊥ := by
  simp only [hostArray,Equiv.symm_apply_apply,Equiv.apply_symm_apply,IU179.Tests.decode _ _ hn]

abbrev slotsAt (n : ℕ) : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm

theorem hostAt (w : Ω) (b : Color κ ≃ (ℕ → Bool)) (p : (#I).ord.ToType)
    (t : ULift.{u} (Fin n) → Color κ) :
    atBits w (hostArray (Set Ω) T c j r v (slotsAt n) p) t =
      (b.trans (streams v)) (IU179.bank T c b r n (j p) t) := by
  ext k
  simp only [IU179.bank,IU179.liftDecoder,Equiv.trans_apply,Equiv.apply_symm_apply]
  change w ∈ (if (T (j p)).decoder (c (j p)) n (fun i => r (t (ULift.up i))) (v k)
    then (⊤ : Set Ω) else ⊥) ↔ _
  change _ ↔ (T (j p)).decoder (c (j p)) n (fun i => r (t (ULift.up i))) (v k) = true
  split
  · exact iff_of_true trivial (by assumption)
  · exact iff_of_false (fun h => h) (by assumption)

variable {X : Fin n → Type u} [Nontrivial (ULift.{u} (Fin n))]

def hostSheet (w : Ω) (b : Color κ ≃ (ℕ → Bool)) (a : Tuple (IU179.Axes X) → Color κ) :
    Obj Ω := (sheets (IU179.Axes X) w).put (fun s => (b.trans (streams v)) (a s.2))

theorem hostRow (w : Ω) (b : Color κ ≃ (ℕ → Bool)) (a : Tuple (IU179.Axes X) → Color κ) :
    w ∈ row (IU179.Axes X) κ (lengthName (Set Ω) (#I).ord)
      (arrayName (hostArray (Set Ω) T c j r v (slotsAt n))) (hostSheet v w b a) ↔
      ∃ i, ReadsFaces (IU179.Axes X) κ (IU179.bank T c b r n i) a := by
  let d := hostArray (Set Ω) T c j r v (slotsAt n)
  let e := b.trans (streams v)
  have eq := rowAt (IU179.Axes X) (ordinals w (#I).ord) (atArray w d)
    (.refl ((sheets (IU179.Axes X) w).put (fun s => e (a s.2))))
  refine eq.trans ?_
  constructor
  · rintro ⟨p,f,hf⟩
    refine ⟨j p,f,fun x => e.injective ?_⟩
    exact (hostAt T c j r v w b p _).symm.trans (hf x)
  · rintro ⟨i,f,hf⟩
    obtain ⟨p,rfl⟩ := j.surjective i
    exact ⟨p,f,fun x => (hostAt T c j r v w b p _).trans (congrArg e (hf x))⟩

theorem hostComplement (w : Ω) (b : Color κ ≃ (ℕ → Bool)) (a : Tuple (IU179.Axes X) → Color κ) :
    w ∈ (row (IU179.Axes X) κ (lengthName (Set Ω) (#I).ord)
      (arrayName (hostArray (Set Ω) T c j r v (slotsAt n))) (hostSheet v w b a))ᶜ ↔
    ∀ i, ∀ L : ∀ t, IU179.Face X t → κ.out, ¬ ∀ x,
      (T i).decoder (c i) n (fun t => L t (IU179.erase x t)) = IU179.bitTable b a x := by
  rw [Set.mem_compl_iff,hostRow,not_exists]
  exact forall_congr' fun i => not_congr (IU179.reads_lift_iff b r _ _)
    |>.trans not_exists

end IU1795.Full
