import MBV.Frame1772

/-! Actual names for the induced embedding and the reverse neighborhood injections. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1400000
noncomputable section
universe u
namespace MixedBV
open Set Order EastonGround EastonBV EastonBV.Name

variable {P V : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "N" => Name B
variable {L : V → PSet.{u}} {c : PosetRO P} {X Y E : Name (PosetRO P)} {G H : BooleanSimpleGraph (PosetRO P) V}

/-- On the piece assigning x to v, a relation name injects the entire
neighborhood of v in Y into the neighborhood of x in X. Totality ranges over
the checked roster. Functionality and injectivity test arbitrary image names. -/
def NameReverseNeighbors (L : V → PSet.{u}) (d : B) (X Y : N) (x v : V) : Prop :=
  ∃ R : N, d ≤ sub R (check (groundPairs L)) ∧
    (∀ y, d ⊓ mem (pair (check (L v)) (check (L y))) Y ≤
      ⨆ z, assignedPairRead L R y (check (L z))) ∧
    (∀ y z, d ⊓ assignedPairRead L R y (check (L z)) ≤
      mem (pair (check (L v)) (check (L y))) Y ⊓ mem (pair (check (L x)) (check (L z))) X) ∧
    (∀ y y', y ≠ y' → ∀ z w : N,
      d ⊓ assignedPairRead L R y z ⊓ assignedPairRead L R y' w ≤ (beq z w)ᶜ) ∧
    ∀ y (z w : N), d ⊓ assignedPairRead L R y z ⊓ assignedPairRead L R y w ≤ beq z w

/-- The forward neighborhood injection is the restriction of the induced
embedding. Reverse injections may depend on the vertex and its image. -/
def ValEmbeddingAt (L : V → PSet.{u}) (c : B) (X Y E : N) : Prop :=
  EmbeddingAt L c X Y E ∧ ∀ x v,
    NameReverseNeighbors L (c ⊓ assignedPairRead L E x (check (L v))) X Y x v

private theorem checked_fibre
    (hl : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    (h : ∀ x (z w : N), c ⊓ assignedPairRead L E x z ⊓ assignedPairRead L E x w ≤ beq z w)
    (x i j : V) (hne : i ≠ j) :
    c ⊓ assignedPairRead L E x (check (L i)) ⊓ assignedPairRead L E x (check (L j)) = ⊥ := by
  apply bot_unique
  apply (h x _ _).trans
  rw [check_beq,ite_eq_right (fun e => hne (hl i j e))]

private theorem checked_inj
    (h : ∀ x y, x ≠ y → ∀ z w : N,
      c ⊓ assignedPairRead L E x z ⊓ assignedPairRead L E y w ≤ (beq z w)ᶜ)
    (x y i : V) (hne : x ≠ y) :
    c ⊓ assignedPairRead L E x (check (L i)) ⊓ assignedPairRead L E y (check (L i)) = ⊥ := by
  apply bot_unique
  apply (h x y hne _ _).trans
  rw [beq_refl,compl_top]

private theorem restrict_read {a b d : B} (h : c ⊓ a = c ⊓ b) (hd : d ≤ c) :
    d ⊓ a = d ⊓ b := by
  have e := congrArg (d ⊓ ·) h
  rwa [← inf_assoc,inf_eq_left.2 hd,← inf_assoc,inf_eq_left.2 hd] at e

/-- Read an arbitrary embedding relation on checked pairs, retaining the
Boolean context. The roster formula exhausts possible names for an image. -/
theorem ValEmbeddingAt.to_map_on
    (hl : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    (hX : ∀ x y, c ⊓ G.bit x y = c ⊓ mem (pair (check (L x)) (check (L y))) X)
    (hY : ∀ x y, c ⊓ H.bit x y = c ⊓ mem (pair (check (L x)) (check (L y))) Y)
    (h : ValEmbeddingAt L c X Y E) :
    ValMapAt c G H (fun x i => assignedPairRead L E x (check (L i))) := by
  let f (x i : V) := assignedPairRead L E x (check (L i))
  refine ⟨⟨?_,checked_fibre hl h.1.fibre,checked_inj h.1.injective,?_⟩,?_⟩
  · intro x
    refine (h.1.total x).trans (iSup_le fun z => ?_)
    rw [roster_at,iSup_inf_eq]
    apply iSup_le
    intro i
    apply le_iSup_of_le i
    have he : beq z (check (L i)) ≤ beq (check (L x)) (check (L x)) := by
      rw [beq_refl]
      exact le_top
    exact (inf_le_inf (pair_congr he le_rfl) le_rfl).trans (mem_congr_item _ _ _)
  · intro x y i j
    have hd : c ⊓ f x i ⊓ f y j ≤ c := inf_le_left.trans inf_le_left
    rw [restrict_read (hX x y) hd,restrict_read (hY i j) hd]
    exact h.1.signs x y (check (L i)) (check (L j))
  · intro x v
    let d := c ⊓ f x v
    obtain ⟨R,_,ht,hs,hi,hu⟩ := h.2 x v
    let g (y z : V) := assignedPairRead L R y (check (L z))
    refine ⟨g,?_,checked_inj hi,checked_fibre hl hu⟩
    intro y
    have hd : d ≤ c := inf_le_left
    change d ⊓ H.bit v y ≤ _
    rw [restrict_read (hY v y) hd]
    apply (le_inf inf_le_left (ht y)).trans
    change d ⊓ (⨆ z, g y z) ≤ _
    rw [inf_iSup_eq]
    apply iSup_mono
    intro z
    exact le_inf inf_le_right ((le_inf (inf_le_left.trans hd) ((hs y z).trans inf_le_right)).trans
      ((hX x z).ge.trans inf_le_right))

theorem ValEmbeddingAt.to_map
    (hl : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    (hX : ∀ x y, G.bit x y = c ⊓ mem (pair (check (L x)) (check (L y))) X)
    (hY : ∀ x y, H.bit x y = c ⊓ mem (pair (check (L x)) (check (L y))) Y)
    (h : ValEmbeddingAt L c X Y E) : ∃ f, ValMapAt c G H f :=
  ⟨_,ValEmbeddingAt.to_map_on hl (fun x y => by rw [hX,inf_left_idem])
    (fun x y => by rw [hY,inf_left_idem]) h⟩

#print axioms NameReverseNeighbors
#print axioms ValEmbeddingAt
#print axioms checked_fibre
#print axioms checked_inj
#print axioms restrict_read
#print axioms ValEmbeddingAt.to_map_on
#print axioms ValEmbeddingAt.to_map

/-- A matrix read at any value name splits into checked image cases. -/
private theorem read_matrix_bound
    (hl : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    (f : V → V → B) (x : V) (z : N) :
    assignedPairRead L (graphMatrix L f) x z ≤ ⨆ i, f x i ⊓ beq z (check (L i)) := by
  change (⨆ p : V × V, f p.1 p.2 ⊓
    beq (pair (check (L x)) z) (pair (check (L p.1)) (check (L p.2)))) ≤ _
  apply iSup_le
  rintro ⟨y,i⟩
  rw [canonicalPair_beq_eq]
  rcases eq_or_ne x y with rfl | ne
  · apply le_iSup_of_le i
    exact inf_le_inf le_rfl inf_le_right
  · rw [check_beq,ite_eq_right (fun e => ne (hl x y e)),bot_inf_eq,inf_bot_eq]
    exact bot_le

private theorem read_matrix_pair
    (hl : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    (f : V → V → B) (x y : V) (z w : N) {t : B}
    (h : ∀ i j, c ⊓ f x i ⊓ f y j ⊓ beq z (check (L i)) ⊓ beq w (check (L j)) ≤ t) :
    c ⊓ assignedPairRead L (graphMatrix L f) x z ⊓
      assignedPairRead L (graphMatrix L f) y w ≤ t := by
  apply (inf_le_inf (inf_le_inf le_rfl (read_matrix_bound hl f x z))
    (read_matrix_bound hl f y w)).trans
  rw [inf_iSup_eq c,iSup_inf_eq]
  apply iSup_le
  intro i
  rw [inf_iSup_eq]
  apply iSup_le
  intro j
  rw [← inf_assoc,← inf_assoc,inf_right_comm _ (beq z (check (L i)))]
  exact h i j

/-- The relation name of a partial injection is functional and injective
also for ungrounded names of its values. -/
private theorem partial_matrix_name
    (hl : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    (f : V → V → B)
    (hu : ∀ x i j, i ≠ j → c ⊓ f x i ⊓ f x j = ⊥)
    (hi : ∀ x y i, x ≠ y → c ⊓ f x i ⊓ f y i = ⊥) :
    let E := graphMatrix L f
    c ≤ sub E (check (groundPairs L)) ∧
    (∀ x y, x ≠ y → ∀ z w : N,
      c ⊓ assignedPairRead L E x z ⊓ assignedPairRead L E y w ≤ (beq z w)ᶜ) ∧
    ∀ x (z w : N), c ⊓ assignedPairRead L E x z ⊓ assignedPairRead L E x w ≤ beq z w := by
  refine ⟨?_,?_,?_⟩
  · change c ≤ ⨅ ij : V × V, f ij.1 ij.2 ⇨
      mem (pair (check (L ij.1)) (check (L ij.2))) (check (groundPairs L))
    apply le_iInf
    intro ij
    have hj : groundPair (L ij.1) (L ij.2) ∈ groundPairs L := PSet.Mem.mk
      (fun xy : V × V => groundPair (L xy.1) (L xy.2)) ij
    rw [← check_groundPair,check_mem_exact,ite_eq_left hj]
    exact le_himp_iff.2 le_top
  · intro x y ne z w
    apply read_matrix_pair hl
    intro i j
    rcases eq_or_ne i j with rfl | hn
    · rw [hi x y i ne,bot_inf_eq,bot_inf_eq]
      exact bot_le
    apply le_compl_iff_disjoint_right.2
    apply disjoint_iff_inf_le.2
    let d := c ⊓ f x i ⊓ f y j ⊓ beq z (check (L i)) ⊓ beq w (check (L j))
    have h1 : d ⊓ beq z w ≤ beq (check (L i)) w :=
      (inf_le_inf (inf_le_left.trans (inf_le_right.trans (beq_symm _ _).le)) le_rfl).trans
        (beq_trans _ _ _)
    exact (le_inf h1 (inf_le_left.trans inf_le_right)).trans ((beq_trans _ _ _).trans
      (by rw [check_beq,ite_eq_right (fun e => hn (hl i j e))]))
  · intro x z w
    apply read_matrix_pair hl
    intro i j
    rcases eq_or_ne i j with rfl | hn
    · exact (le_inf (inf_le_left.trans inf_le_right)
        (inf_le_right.trans (beq_symm _ _).le)).trans (beq_trans _ _ _)
    rw [hu x i j hn,bot_inf_eq,bot_inf_eq]
    exact bot_le

#print axioms read_matrix_bound
#print axioms read_matrix_pair
#print axioms partial_matrix_name

private theorem actual_reverse
    (hl : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    (hX : ∀ x y, c ⊓ G.bit x y = c ⊓ mem (pair (check (L x)) (check (L y))) X)
    (hY : ∀ x y, c ⊓ H.bit x y = c ⊓ mem (pair (check (L x)) (check (L y))) Y)
    {d : B} (hd : d ≤ c) {x v : V} (h : ReverseNeighbors d G H x v) :
    NameReverseNeighbors L d X Y x v := by
  obtain ⟨g,ht,hi,hu⟩ := h
  -- Discard any pairs outside either neighborhood.
  let m (y z : V) := g y z ⊓ H.bit v y ⊓ G.bit x z
  have hm (y z : V) : m y z ≤ g y z := inf_le_left.trans inf_le_left
  have hmU (y i j : V) (hne : i ≠ j) : d ⊓ m y i ⊓ m y j = ⊥ :=
    bot_unique ((inf_le_inf (inf_le_inf le_rfl (hm y i)) (hm y j)).trans (hu y i j hne).le)
  have hmI (y y' i : V) (hne : y ≠ y') : d ⊓ m y i ⊓ m y' i = ⊥ :=
    bot_unique ((inf_le_inf (inf_le_inf le_rfl (hm y i)) (hm y' i)).trans (hi y y' i hne).le)
  obtain ⟨hs,hin,hfn⟩ := partial_matrix_name hl m hmU hmI
  refine ⟨graphMatrix L m,hs,?_,?_,hin,hfn⟩
  · intro y
    rw [← restrict_read (hY v y) hd]
    apply (le_inf inf_le_right (ht y)).trans
    rw [inf_iSup_eq]
    apply iSup_mono
    intro z
    rw [assignedPairRead,ground_graphMatrix_read L hl]
    exact le_inf (le_inf (inf_le_right.trans inf_le_left) inf_le_left)
      (inf_le_right.trans inf_le_right)
  · intro y z
    rw [assignedPairRead,ground_graphMatrix_read L hl]
    have h₁ : m y z ≤ H.bit v y := inf_le_left.trans inf_le_right
    have h₂ : m y z ≤ G.bit x z := inf_le_right
    exact le_inf ((inf_le_inf hd h₁).trans ((hY v y).le.trans inf_le_right))
      ((inf_le_inf hd h₂).trans ((hX x z).le.trans inf_le_right))

#print axioms actual_reverse

/-- Conversely the matrix itself supplies an actual relation name. This
works even when the context is not the truth of a single condition. -/
theorem MapAt.to_embedding
    (hl : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    (hX : ∀ x y, c ⊓ G.bit x y = c ⊓ mem (pair (check (L x)) (check (L y))) X)
    (hY : ∀ x y, c ⊓ H.bit x y = c ⊓ mem (pair (check (L x)) (check (L y))) Y)
    {f : V → V → B} (h : MapAt c G H f) :
    EmbeddingAt L c X Y (graphMatrix L f) := by
  obtain ⟨hs,hi,hu⟩ := partial_matrix_name hl f h.unique h.inj
  refine ⟨hs,?_,hu,hi,?_⟩
  · intro x
    apply (h.total x).trans
    apply iSup_le
    intro i
    apply le_iSup_of_le (check (L i))
    rw [roster_at,assignedPairRead,ground_graphMatrix_read L hl]
    exact le_inf (le_iSup_of_le i (by rw [beq_refl]; exact le_top)) le_rfl
  · intro x y z w
    let a := mem (pair (check (L x)) (check (L y))) X
    let b := mem (pair z w) Y
    let d := c ⊓ assignedPairRead L (graphMatrix L f) x z ⊓ assignedPairRead L (graphMatrix L f) y w
    have he : d ≤ (a ⇨ b) ⊓ (b ⇨ a) := by
      apply read_matrix_pair hl
      intro i j
      let t := c ⊓ f x i ⊓ f y j
      let u := t ⊓ beq z (check (L i)) ⊓ beq w (check (L j))
      have ht : u ≤ t := inf_le_left.trans inf_le_left
      have hc : u ≤ c := ht.trans (inf_le_left.trans inf_le_left)
      have ha := restrict_read (h.signs x y i j) ht
      rw [restrict_read (hX x y) hc,restrict_read (hY i j) hc] at ha
      have hp : u ≤ beq (pair z w) (pair (check (L i)) (check (L j))) :=
        pair_congr (inf_le_left.trans inf_le_right) inf_le_right
      have hab : u ⊓ a = u ⊓ b := by
        apply ha.trans
        exact le_antisymm
          (le_inf inf_le_left ((inf_le_inf (hp.trans (beq_symm _ _).le) le_rfl).trans
            (mem_congr_item _ _ _)))
          (le_inf inf_le_left ((inf_le_inf hp le_rfl).trans (mem_congr_item _ _ _)))
      exact le_inf (le_himp_iff.2 (hab.le.trans inf_le_right))
        (le_himp_iff.2 (hab.ge.trans inf_le_right))
    exact le_antisymm (le_inf inf_le_left (le_himp_iff.1 (he.trans inf_le_left)))
      (le_inf inf_le_left (le_himp_iff.1 (he.trans inf_le_right)))

#print axioms MapAt.to_embedding

theorem ValMapAt.to_embedding
    (hl : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    (hX : ∀ x y, c ⊓ G.bit x y = c ⊓ mem (pair (check (L x)) (check (L y))) X)
    (hY : ∀ x y, c ⊓ H.bit x y = c ⊓ mem (pair (check (L x)) (check (L y))) Y)
    {f : V → V → B} (h : ValMapAt c G H f) :
    ValEmbeddingAt L c X Y (graphMatrix L f) := by
  refine ⟨h.1.to_embedding hl hX hY,?_⟩
  · intro x v
    rw [assignedPairRead,ground_graphMatrix_read L hl]
    exact actual_reverse hl hX hY inf_le_left (h.2 x v)

#print axioms ValMapAt.to_embedding
end MixedBV
end
