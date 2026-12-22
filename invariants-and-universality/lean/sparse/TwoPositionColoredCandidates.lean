module
public import TwoPositionColorReadout

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.TwoPosition.ColorReadout
noncomputable section

section Encoding

variable {X Γ P : Type u} (G : SimpleGraph X) (c : X → Γ)

abbrev CodeVertex (X Γ P : Type u) := Option (X ⊕ (Γ ⊕ P))

def vOrig (x : X) : CodeVertex X Γ P := some (.inl x)
def vMarker (b : Γ) : CodeVertex X Γ P := some (.inr (.inl b))
def vSpare (p : P) : CodeVertex X Γ P := some (.inr (.inr p))

def codeAdj : CodeVertex X Γ P → CodeVertex X Γ P → Prop
  | some (.inl x),some (.inl y) => G.Adj x y
  | some (.inl x),some (.inr (.inl b)) | some (.inr (.inl b)),some (.inl x) => b = c x
  | none,some (.inr _) | some (.inr _),none => True
  | _,_ => False

def code : SimpleGraph (CodeVertex X Γ P) where
  Adj := codeAdj G c
  symm.symm := by
    rintro (_|(x|(b|p))) (_|(y|(e|q))) h <;> try exact h
    exact (show G.Adj x y from h).symm
  loopless.irrefl := by
    rintro (_|(x|(b|p))) h <;> try exact h
    exact (show G.Adj x x from h).ne rfl

def vOrigIn : G ↪g code (P := P) G c where
  toEmbedding := ⟨vOrig,fun _ _ h => Sum.inl.inj (Option.some.inj h)⟩
  map_rel_iff' := Iff.rfl

theorem code_card {t : Cardinal.{u}} (ht : ℵ₀ ≤ t) (hX : Cardinal.mk X ≤ t)
    (hΓ : Cardinal.mk Γ ≤ t) (hP : Cardinal.mk P ≤ t) :
    Cardinal.mk (CodeVertex X Γ P) ≤ t := by
  simp only [Cardinal.mk_option,Cardinal.mk_sum,Cardinal.lift_id]
  exact (add_le_add (Cardinal.add_le_of_le ht hX (Cardinal.add_le_of_le ht hΓ hP)) le_rfl).trans_eq
    (Cardinal.add_one_eq ht)

def origStar (x : X) :
    Option (G.neighborSet x) ≃ (code (P := P) G c).neighborSet (vOrig x) := by
  let f : Option (G.neighborSet x) → (code (P := P) G c).neighborSet (vOrig x)
    | none => ⟨vMarker (c x),rfl⟩
    | some y => ⟨vOrig y.val,y.property⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro (_|y) (_|z) h
    · rfl
    · exact (Sum.inr_ne_inl (Option.some.inj (congrArg Subtype.val h))).elim
    · exact (Sum.inl_ne_inr (Option.some.inj (congrArg Subtype.val h))).elim
    · exact congrArg some (Subtype.ext (Sum.inl.inj (Option.some.inj (congrArg Subtype.val h))))
  · rintro ⟨(_|(y|(b|p))),h⟩
    · exact h.elim
    · exact ⟨some ⟨y,h⟩,rfl⟩
    · have he : b = c x := h
      subst b
      exact ⟨none,rfl⟩
    · exact h.elim

def markerStar (b : Γ) :
    (code (P := P) G c).neighborSet (vMarker b) ↪ Option {x : X // c x = b} where
  toFun z := match z with
    | ⟨none,_⟩ => none
    | ⟨some (.inl x),h⟩ => some ⟨x,Eq.symm (show b = c x from h)⟩
    | ⟨some (.inr (.inl _)),h⟩ => False.elim h
    | ⟨some (.inr (.inr _)),h⟩ => False.elim h
  inj' := by
    rintro ⟨(_|(x|(b'|p))),hx⟩ ⟨(_|(y|(e|q))),hy⟩ h
    all_goals try exact hx.elim
    all_goals try exact hy.elim
    · rfl
    · exact (Option.some_ne_none _ h.symm).elim
    · exact (Option.some_ne_none _ h).elim
    · exact Subtype.ext (congrArg (fun z : {x : X // c x = b} => vOrig (Γ := Γ) (P := P) z.val)
        (Option.some.inj h))

def centerStar : (code (P := P) G c).neighborSet none ↪ (Γ ⊕ P) where
  toFun z := match z with
    | ⟨none,h⟩ => False.elim h
    | ⟨some (.inl _),h⟩ => False.elim h
    | ⟨some (.inr p),_⟩ => p
  inj' := by
    rintro ⟨(_|(x|p)),hx⟩ ⟨(_|(y|q)),hy⟩ h
    all_goals try exact hx.elim
    all_goals try exact hy.elim
    exact Subtype.ext (congrArg (fun p : Γ ⊕ P => (some (Sum.inr p) : CodeVertex X Γ P)) h)

theorem spare_star (p : P) : valency (code G c) (vSpare (X := X) (Γ := Γ) p) ≤ 1 := by
  have h : (code G c).neighborSet (vSpare (X := X) (Γ := Γ) p) ⊆ {none} := by
    rintro (_|(_|(_|_))) hh
    · rfl
    all_goals exact hh.elim
  exact (Cardinal.mk_le_mk_of_subset h).trans_eq (Cardinal.mk_singleton _)

def codeLabel (d : X → Cardinal.{u}) (b : Γ → Cardinal.{u}) (χ : Cardinal.{u}) :
    CodeVertex X Γ P → Cardinal.{u}
  | none => χ
  | some (.inl x) => markedLabel (d x)
  | some (.inr (.inl γ)) => b γ
  | some (.inr (.inr _)) => 1

theorem code_label_bounds (d : X → Cardinal.{u}) (b : Γ → Cardinal.{u}) (χ : Cardinal.{u})
    (hχ : ℵ₀ ≤ χ) (hΓ : Cardinal.mk Γ ≤ χ) (hP : Cardinal.mk P ≤ χ)
    (hd : ∀ x, valency G x ≤ d x) (hb : ∀ γ, ℵ₀ ≤ b γ)
    (hColor : ∀ γ, Cardinal.mk {x : X // c x = γ} ≤ b γ) :
    ∀ v : CodeVertex X Γ P, valency (code G c) v ≤ codeLabel d b χ v := by
  classical
  rintro (_|(x|(γ|p)))
  · exact (Cardinal.mk_le_of_injective (centerStar (P := P) G c).injective).trans
      (by rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]; exact Cardinal.add_le_of_le hχ hΓ hP)
  · have hE := (Cardinal.mk_congr (origStar (P := P) G c x)).symm
    rw [Cardinal.mk_option] at hE
    change valency (code G c) (vOrig x) = valency G x + 1 at hE
    change valency (code G c) (vOrig x) ≤ markedLabel (d x)
    rw [hE,markedLabel]
    split
    · exact add_le_add (hd x) le_rfl
    · exact (add_le_add (hd x) le_rfl).trans_eq (Cardinal.add_one_eq (le_of_not_gt ‹_›))
  · have he := Cardinal.mk_le_of_injective (markerStar (P := P) G c γ).injective
    rw [Cardinal.mk_option] at he
    exact he.trans ((add_le_add (hColor γ) le_rfl).trans_eq (Cardinal.add_one_eq (hb γ)))
  · exact spare_star G c p

theorem code_labels_lt {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (d : X → Cardinal.{u})
    (b : Γ → Cardinal.{u}) (χ : Cardinal.{u}) (hd : ∀ x, d x < κ) (hb : ∀ γ, b γ < κ)
    (hχ : χ < κ) : ∀ v : CodeVertex X Γ P, codeLabel d b χ v < κ := by
  classical
  rintro (_|(x|(γ|p)))
  · exact hχ
  · change markedLabel (d x) < κ
    unfold markedLabel
    split
    · exact Cardinal.add_one_lt_of_lt hκ (hd x)
    · exact hd x
  · exact hb γ
  · exact (by simp : (1 : Cardinal.{u}) < ℵ₀).trans_le hκ

end Encoding

/-- The uncolored labeled universal host supplied by the first pass in
Lemma 17.5.3. Embeddings preserve stored labels in addition to induced
adjacency; no equality of actual local valencies is required. -/
structure LabelUniversal {W : Type u} (H : SimpleGraph W) (label : W → Cardinal.{u})
    (κ t : Cardinal.{u}) : Prop where
  size : Cardinal.mk W ≤ t
  bound : ∀ w, valency H w ≤ label w
  universal : ∀ (X : Type u) (G : SimpleGraph X) (d : X → Cardinal.{u}),
    Cardinal.mk X ≤ t → (∀ x, valency G x ≤ d x) → (∀ x, d x < κ) →
    ∃ e : G ↪g H, ∀ x, label (e x) = d x

/-- From one labeled universal obtain ≤t actual colored candidates,
each obeying the exact fiber caps, receiving every colored labeled guest.
The passage from this family to a single cap-preserving host remains
the separate cardinal induction/amalgamation step. -/
theorem colored_candidate_cover {W Γ : Type u} (H : SimpleGraph W)
    (label : W → Cardinal.{u}) {κ t χ : Cardinal.{u}} (A : LabelUniversal H label κ t)
    (hχ : ℵ₀ ≤ χ) (ht : (2 : Cardinal.{u}) ^ χ ≤ t) (hχκ : χ < κ)
    (hΓ : Cardinal.mk Γ ≤ χ) (b : Γ → Cardinal.{u}) (hb : ∀ γ, ℵ₀ ≤ b γ)
    (hbκ : ∀ γ, b γ < κ) :
    Cardinal.mk (LocatedMarkers H label χ b) ≤ t ∧
    ∀ (X : Type u) (G : SimpleGraph X) (d : X → Cardinal.{u}) (c : X → Γ),
      Cardinal.mk X ≤ t → (∀ x, valency G x ≤ d x) → (∀ x, d x < κ) →
      (∀ γ, Cardinal.mk {x : X // c x = γ} ≤ b γ) →
      ∃ p : LocatedMarkers H label χ b,
        let M := atPlacement H label b A.bound p
        ∃ f : G ↪g colored M, ∀ x, restored M (f x) = d x ∧ color M (f x) = c x := by
  refine ⟨placements_at_most_t H label χ t b hχ ht A.size hΓ A.bound,?_⟩
  intro X G d c hX hd hdκ hColor
  let P := χ.out
  have hP : Cardinal.mk P = χ := Cardinal.mk_out χ
  have hχt : χ ≤ t := (Cardinal.cantor χ).le.trans ht
  let G' := code (P := P) G c
  let d' := codeLabel (P := P) d b χ
  obtain ⟨e,he⟩ := A.universal (CodeVertex X Γ P) G' d'
    (code_card (hχ.trans hχt) hX (hΓ.trans hχt) (hP.trans_le hχt))
    (code_label_bounds G c d b χ hχ hΓ hP.le hd hb hColor)
    (code_labels_lt (hχ.trans hχκ.le) d b χ hdκ hbκ hχκ)
  let f : Γ ↪ H.neighborSet (e none) :=
    ⟨fun γ => ⟨e (vMarker γ), e.toHom.map_adj (show G'.Adj none (vMarker γ) by trivial)⟩,
      fun _ _ h => Sum.inl.inj (Sum.inr.inj (Option.some.inj (e.injective (congrArg Subtype.val h))))⟩
  let p : LocatedMarkers H label χ b := ⟨⟨e none,he none⟩,f,fun γ => (he (vMarker γ)).le⟩
  let M := atPlacement H label b A.bound p
  let g := e.comp (vOrigIn G c)
  have hne (x : X) : g x ∉ (Set.range M.mark ∪ M.extraExcluded) := by
    rintro (⟨γ,hh⟩|hh)
    · exact Sum.inr_ne_inl (Option.some.inj (e.injective hh))
    · have hx : g x = e none := hh
      exact Option.some_ne_none _ (e.injective hx)
  have hAdj (x : X) (γ : Γ) : M.graph.Adj (g x) (M.mark γ) ↔ γ = c x :=
    e.map_adj_iff
  have hLab (x : X) : M.label (g x) = markedLabel (d x) := he (vOrig x)
  let j := coloredIn M g c hne hAdj
  exact ⟨p,j,fun x => ⟨recovered_label M g c d hne hAdj hLab x,recovered_color M g c hne hAdj x⟩⟩

#print axioms code_label_bounds
#print axioms colored_candidate_cover

end
end IU.Root.TwoPosition.ColorReadout
