import FaceComparison1795

/-! Reindexing one finite array of faces. No constraints are placed on
the label functions, nor are labelings shared between different tables. -/
noncomputable section
namespace IU179
open Cardinal IU1631 IU1794 InvariantsUniversality.MissingColors
universe u

variable {κ θ : Cardinal.{u}} {n : ℕ} {J : Type u}

/-- The complement of the ordinary bit decoder list on these exact axes. -/
def Unseen (X : Fin n → Type u) (D : J → (Fin n → κ.out) → ℕ → Bool) :=
  {A : (∀ i, X i) → ℕ → Bool // ∀ j, ∀ L : ∀ i, Face X i → κ.out,
    ¬ ∀ x, D j (fun i => L i (erase x i)) = A x}

theorem colorLabels (κ : Cardinal.{u}) : Nonempty (Color κ ≃ κ.out) :=
  Cardinal.eq.mp ((mk_ord_toType κ).trans (mk_out κ).symm)

/-- An ordinary omitted-table statement implies a lower bound on the
literal tagged axes. This is the reverse of the public finite reindexing. -/
theorem MissingFaces.axes (h : MissingFaces κ θ) (hc : κ = 𝔠) (hn : 2 ≤ n) :
    ∃ X : Fin n → Type u, (∀ i, #(X i) ≤ θ) ∧ FaceBoundAt κ (Axes X) := by
  obtain ⟨b⟩ := colorBits hc
  obtain ⟨r⟩ := colorLabels κ
  obtain ⟨X,hx,noRead⟩ := h n hn
  refine ⟨X,hx,fun J D cov => le_of_not_gt fun hJ => ?_⟩
  obtain ⟨A,miss⟩ := noRead J hJ (fun j a => b (D j (fun i => r.symm (a i.down))))
  obtain ⟨j,L,hL⟩ := cov (fun y => b.symm (A (fun i => y (ULift.up i))))
  apply miss j (fun i t => r (L (ULift.up i) t))
  intro x
  simp only [Equiv.symm_apply_apply]
  exact b.eq_symm_apply.mp (hL (liftTuple x))

theorem axes_card (n : ℕ) : #(ULift.{u} (Fin n)) = n := by
  rw [mk_uLift, mk_fin, lift_natCast]

theorem faceNumbers_iff_missing (hc : κ = 𝔠) (ht : θ ≤ κ) :
    FaceNumbers κ θ ↔ MissingFaces κ θ := by
  refine ⟨fun h => h.lower.missing hc, fun h => FaceLower.toNumbers ?_
    (aleph0_le_continuum.trans_eq hc.symm) ht⟩
  intro n hn
  obtain ⟨X,hx,b⟩ := h.axes hc hn
  exact ⟨_,Axes X,axes_card _,fun i => hx i.down,b⟩

def liftDecoder (b : Color κ ≃ (ℕ → Bool)) (r : Color κ ≃ κ.out)
    (D : (Fin n → κ.out) → ℕ → Bool) (c : ULift.{u} (Fin n) → Color κ) : Color κ :=
  b.symm (D (fun i => r (c (ULift.up i))))

def bitTable {X : Fin n → Type u} (b : Color κ ≃ (ℕ → Bool))
    (A : Tuple (Axes X) → Color κ) (x : ∀ i, X i) := b (A (liftTuple x))

theorem reads_lift_iff {X : Fin n → Type u} (b : Color κ ≃ (ℕ → Bool))
    (r : Color κ ≃ κ.out) (D : (Fin n → κ.out) → ℕ → Bool)
    (A : Tuple (Axes X) → Color κ) :
    ReadsFaces (Axes X) κ (liftDecoder b r D) A ↔
    ∃ L : ∀ i, Face X i → κ.out, ∀ x, D (fun i => L i (erase x i)) = bitTable b A x := by
  rw [reads_iff]
  constructor
  · rintro ⟨l,h⟩
    refine ⟨fun i t => r (l (ULift.up i) t), fun x => ?_⟩
    exact b.symm_apply_eq.mp (h (liftTuple x))
  · rintro ⟨L,h⟩
    refine ⟨fun i t => r.symm (L i.down t), fun x => ?_⟩
    simp only [liftDecoder, Equiv.apply_symm_apply]
    exact b.symm_apply_eq.mpr (h (fun i => x (ULift.up i)))

/-- The entire missed sets correspond by a bijection, not only individual
examples of unreadable tables. -/
def unreadEquiv {X : Fin n → Type u} (b : Color κ ≃ (ℕ → Bool))
    (r : Color κ ≃ κ.out) (D : J → (Fin n → κ.out) → ℕ → Bool) :
    Unread (Axes X) (fun j => liftDecoder b r (D j)) ≃ Unseen X D where
  toFun a := ⟨bitTable b a.val,fun j L h =>
    a.property j ((reads_lift_iff b r (D j) a.val).mpr ⟨L,h⟩)⟩
  invFun a := ⟨fun y => b.symm (a.val (fun i => y (ULift.up i))), by
    intro j hj
    obtain ⟨L,h⟩ := (reads_lift_iff _ _ _ _).mp hj
    exact a.property j L (fun x => (h x).trans (b.apply_symm_apply _))⟩
  left_inv a := Subtype.ext (funext fun y => b.symm_apply_apply (a.val y))
  right_inv a := Subtype.ext (funext fun x => b.apply_symm_apply (a.val x))

theorem FaceBoundAt.unseen {X : Fin n → Type u} (h : FaceBoundAt κ (Axes X))
    (hc : κ = 𝔠) (hn : 2 ≤ n) (hx : ∀ i, #(X i) ≤ κ)
    (hj : #J < 2 ^ κ) (D : J → (Fin n → κ.out) → ℕ → Bool) :
    #(Unseen X D) = 2 ^ κ := by
  obtain ⟨b⟩ := colorBits hc
  obtain ⟨r⟩ := colorLabels κ
  have := (faceInstances hn (axes_card.{u} n)).2
  refine (Cardinal.eq.mpr ⟨unreadEquiv (X := X) b r D⟩).symm.trans ?_
  exact h.unread (aleph0_le_continuum.trans_eq hc.symm)
    (fun i => hx i.down) (mk_ord_toType κ) hj _

/-- The axes work for every small bank, before any host list is fixed. -/
theorem FaceNumbers.many (h : FaceNumbers κ θ) (hc : κ = 𝔠) (ht : θ ≤ κ) (hn : 2 ≤ n) :
    ∃ X : Fin n → Type u, (∀ i, #(X i) ≤ θ) ∧
      ExactDecoderNumber (k := κ) (dropFace (Axes X)) (2 ^ κ) ∧
      ∀ (J : Type u), #J < 2 ^ κ → ∀ D : J → (Fin n → κ.out) → ℕ → Bool,
        #(Unseen X D) = 2 ^ κ := by
  obtain ⟨X,hx,b⟩ := (h.lower.missing hc).axes hc hn
  have := (faceInstances hn (axes_card.{u} n)).2
  exact ⟨X,hx,b.exactNumber (aleph0_le_continuum.trans_eq hc.symm)
    (fun i => (hx i.down).trans ht),
    fun _ hJ D => b.unseen hc hn (fun i => (hx i).trans ht) hJ D⟩

end IU179
