import FixedShkarin

/-! Finite tuples of ordinal names are locally ground tuples. Package a table of Boolean
coefficients as a genuine decoder graph on all named inputs, then apply the published
omission theorem to this graph. -/
noncomputable section
namespace FixedCardinal.SectionHost
open Cardinal EastonBV EastonBV.Name IU1794 IU1631
universe u
variable {I B J : Type u} [CompleteBooleanAlgebra B] {κ θ : Cardinal.{u}}

def digits : Color (ℵ₀ : Cardinal.{u}) ≃ ℕ :=
  (Cardinal.lift_mk_eq'.mp (show lift.{0} #(Color (ℵ₀ : Cardinal.{u})) =
    lift.{u} #ℕ by rw [Color,mk_ord_toType,mk_nat,lift_aleph0,lift_aleph0])).some

def realOf (a : ℕ → B) : Name B :=
  Coeff.subset (b := (ℵ₀ : Cardinal.{u}).ord) (fun i => a (digits i))

def readReal (x : Name B) (n : ℕ) : B :=
  mem (checked B (digits.symm n)) x

theorem real_eq {x : Name B} (hx : ⊤ ≤ sub x (check (ordPreset (ℵ₀ : Cardinal.{u}).ord)))
    {a : ℕ → B} {p : B} (h : ∀ n, p ⊓ readReal x n = p ⊓ a n) :
    p ≤ beq x (realOf a) := by
  have e := Power.normalize (κ := ℵ₀) (le_top.trans hx : p ≤ _)
  refine (le_inf e ?_).trans (beq_trans _ _ _)
  change p ≤ beq (Coeff.subset (b := (ℵ₀ : Cardinal.{u}).ord)
    (fun i => mem (checked B i) x)) (Coeff.subset (fun i => a (digits i)))
  rw [Coeff.eq]
  refine le_iInf fun i => ?_
  have hi := h (digits i)
  simp only [readReal, Equiv.symm_apply_apply] at hi
  exact le_inf (le_himp_iff.mpr (hi.le.trans inf_le_right))
    (le_himp_iff.mpr (hi.ge.trans inf_le_right))

def wordGraph (D : (I → Color κ) → ℕ → B) : Name B :=
  .sup (I → Color κ) (fun a => pair (groundArray B a) (realOf (D a))) (fun _ => ⊤)

theorem wordGraph_at (D : (I → Color κ) → ℕ → B) (t : I → Name B) (y : Name B) :
    atTuple (wordGraph D) t y = ⨆ a, region t a ⊓ beq y (realOf (D a)) := by
  change (⨆ a, (⊤ : B) ⊓ beq (pair (graph t) y) (pair (groundArray B a) (realOf (D a)))) = _
  simp only [top_inf_eq, canonicalPair_beq_eq, groundArray, graph_eq, region]

theorem wordGraph_typed [Finite I] (D : (I → Color κ) → ℕ → B) :
    ⊤ ≤ outputDecoder I κ (Cantor B) (wordGraph D) := by
  refine le_iInf fun t => le_himp_iff.mpr ?_
  rw [top_inf_eq]
  refine le_inf ?_ (le_iInf fun y => le_iInf fun z => le_himp_iff.mpr ?_)
  · have h : tupleType κ t = ⨆ a : I → Color κ, region t a := by
      unfold tupleType region checked
      simp only [checkedRoster_mem, iInf_iSup_eq_of_finite]
    rw [h]
    refine iSup_le fun a => le_iSup_of_le (realOf (D a)) (le_inf ?_ ?_)
    · rw [Cantor, Power.mem_name, realOf, Coeff.bounded]
      exact le_top
    · rw [wordGraph_at]
      exact le_iSup_of_le a (le_inf le_rfl (le_top.trans (beq_refl _).ge))
  · apply inf_le_of_right_le
    rw [wordGraph_at, wordGraph_at, iSup_inf_eq]
    refine iSup_le fun a => ?_
    rw [inf_iSup_eq]
    refine iSup_le fun b => ?_
    rcases eq_or_ne a b with rfl | hab
    · exact (inf_le_inf (inf_le_right : _ ⊓ beq y _ ≤ _)
        (inf_le_right.trans_eq (beq_symm _ _))).trans (beq_trans _ _ _)
    · exact (inf_le_inf inf_le_left inf_le_left).trans
        ((disjoint_iff_inf_le.mp (region_apart t hab)).trans bot_le)

theorem block_coefficients [Fintype I] [Nontrivial I] {X : I → Type u}
    (h : FaceResult B κ θ X) (hj : #J < 2 ^ κ) (D : J → (I → Color κ) → ℕ → B) :
    ∃ A : Tuple X → ℕ → B, ∀ (j : J) (f : TaggedFace X → Color κ) (p : B),
      (∀ x k, p ⊓ A x k = p ⊓ D j (fun i => f (tag X x i)) k) → p = ⊥ := by
  obtain ⟨a,ha,miss⟩ := h.omitDecoders hj (fun j => wordGraph (D j))
    (fun j => wordGraph_typed (D j))
  refine ⟨fun x => readReal (a x), ?_⟩
  intro j f p he
  refine bot_unique (le_trans ?_ (miss j (fun i => checked B (f i))).le)
  refine le_inf le_top (le_inf (le_iInf fun i => le_top.trans
    (checkedRoster_mem_at κ.ord (f i)).ge) (le_iInf fun x => ?_))
  rw [wordGraph_at]
  exact le_iSup_of_le (fun i => f (tag X x i)) (le_inf
    (le_iInf fun _ => le_top.trans (beq_refl _).ge) (real_eq (ha x) (he x)))

end FixedCardinal.SectionHost
