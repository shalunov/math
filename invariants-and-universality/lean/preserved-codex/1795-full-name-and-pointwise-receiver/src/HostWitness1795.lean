import HostArray1795

/-! Name the actual assembled tests, the entire array, and the tables
for an arbitrary family of hosts. Every exponent uses the same choices. -/
noncomputable section
namespace IU1795.Full
open Cardinal EastonBV EastonBV.Name EastonBV.SetFormula IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Full
universe u
variable {Ω X Y Z I : Type u} {κ θ q : Cardinal.{u}} {w : Ω}
open TopologicalSpace

variable {n : ℕ} {H : I → Type u} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]

theorem streamsAvailable : Nonempty (N.{u} ≃ ℕ) := by
  obtain ⟨d⟩ := Cardinal.denumerable_iff.mpr (mk_ord_toType (ℵ₀ : Cardinal.{u}))
  let _ := d
  exact ⟨Denumerable.eqv N⟩

theorem nameAlternative (T : ∀ i, IU179.Tests (H i) κ) (c : ∀ i, (T i).Label ↪ κ.out)
    (j : (#I).ord.ToType ≃ I) (r : Color κ ≃ κ.out) (v : N.{u} ≃ ℕ)
    (X : Fin n → Type u) [Nontrivial (ULift.{u} (Fin n))]
    (b : Color κ ≃ (ℕ → Bool)) (a : IU179.alternatives T c X) (w : Ω) :
    ∃ t : Tuple (IU179.Axes X) → Color κ, IU179.bitTable b t = a.val ∧
      Holds w (hostSheet v w b t) (tables (Set Ω) (IU179.Axes X)) ∧
      w ∈ (row (IU179.Axes X) κ (lengthName (Set Ω) (#I).ord)
        (arrayName (hostArray (Set Ω) T c j r v (slotsAt n))) (hostSheet v w b t))ᶜ := by
  let t (x : Tuple (IU179.Axes X)) := b.symm (a.val (fun i => x (ULift.up i)))
  have eq : IU179.bitTable b t = a.val := funext fun _ => b.apply_symm_apply _
  refine ⟨t,eq,(sheets (IU179.Axes X) w).typed _,(hostComplement T c j r v w b t).mpr ?_⟩
  rw [eq]
  exact a.property

/-- Each host gets one row. Each arity gets one table, whose value
on every tuple is the exact bit sequence used by the guest proof. -/
def HostNames (w : Ω) (H : I → Type u) [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    (κ θ : Cardinal.{u}) : Prop :=
  ∃ (T : ∀ i, IU179.Tests (H i) κ) (c : ∀ i, (T i).Label ↪ κ.out)
    (j : (#I).ord.ToType ≃ I) (r : Color κ ≃ κ.out) (v : N.{u} ≃ ℕ)
    (b : Color κ ≃ (ℕ → Bool)) (S : IU179.Tables.{u}),
    (∀ m i, #(S.X m i) ≤ θ) ∧ #S.Coord ≤ θ ∧ Nonempty S.Coord ∧ IU179.Blocked T S ∧
    ∀ m : ℕ, ∃ t : Tuple (IU179.Axes (S.X m)) → Color κ,
      let W := arrayName (hostArray (Set Ω) T c j r v (slotsAt (m+2)))
      let A := hostSheet v w b t
      IU179.bitTable b t = S.bit m ∧
      Holds w W (space (lengthName (Set Ω) (#I).ord)
        (decoders (Set Ω) (ULift.{u} (Fin (m+2))) κ)) ∧
      Holds w A (tables (Set Ω) (IU179.Axes (S.X m))) ∧
      w ∈ (row (IU179.Axes (S.X m)) κ (lengthName (Set Ω) (#I).ord) W A)ᶜ

theorem hostNamesOfOmission (w : Ω) (eq : κ = 𝔠) (h : IU179.FullOmission H κ θ) :
    HostNames w H κ θ := by
  obtain ⟨T,c,X,hx,_,many,ok⟩ := h
  obtain ⟨j⟩ : Nonempty ((#I).ord.ToType ≃ I) := Cardinal.eq.mp (mk_ord_toType _)
  obtain ⟨r⟩ := IU179.colorLabels κ
  obtain ⟨v⟩ := streamsAvailable.{u}
  obtain ⟨b⟩ := IU179.colorBits eq
  have ne (m : ℕ) : Nonempty (IU179.alternatives T c (X m)) :=
    mk_ne_zero_iff.mp ((many m).trans_ne (zero_le.trans_lt (cantor κ)).ne')
  let a := fun m => (ne m).some
  obtain ⟨size,inhab,blocked,_⟩ := ok a
  refine ⟨T,c,j,r,v,b,⟨X,fun m => (a m).val⟩,hx,size,inhab,blocked,fun m => ?_⟩
  obtain ⟨t,hbit,typed,miss⟩ := nameAlternative T c j r v (X m) b (a m) w
  refine ⟨t,hbit,?_,typed,miss⟩
  unfold Holds
  rw [arrayTyped]
  trivial

/-- No theorem about another model is assumed. The left and right
sides are sets of points in the very same ordinary interpretation. -/
theorem ordinaryValue (Ω : Type u) (T : Obj Ω) (κ q : Cardinal.{u}) :
    dataValue κ q T ≤ {w : Ω | IU179.Ordinary1795 κ (sizeAt w T)} := by
  intro w h
  obtain ⟨eq,_,lt,faces⟩ := (dataAt w T κ q).mp h
  exact IU179.ordinary1795 eq faces lt.le

variable [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)]

theorem guestValue (Ω : Type u) (T : Obj Ω) (κ q : Cardinal.{u})
    (hI : #I < q) (hW : ∀ i, IU179.WeightAtMost (H i) κ)
    (hH : ∀ i, MetrizableSpace (H i) ∨ IU179.HasInvBase (H i)) :
    dataValue κ q T ≤ {w : Ω |
      HostNames w H κ (sizeAt w T) ∧ IU179.Guests1795 H (sizeAt w T)} := by
  intro w h
  obtain ⟨eq,rfl,lt,faces⟩ := (dataAt w T κ q).mp h
  obtain ⟨omitted,guests⟩ := ((IU179.ordinary1795 eq faces lt.le) H hW hH).2 hI
  exact ⟨hostNamesOfOmission w eq omitted,guests⟩

end IU1795.Full
