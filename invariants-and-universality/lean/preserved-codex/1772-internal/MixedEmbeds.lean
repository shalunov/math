import MixedTransfer
/-! Partial embeddings with an actual name for the relation. The source
and target slots are restricted to live vertices before testing totality.
Extra unused slots occur only in the coordinate matrices. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Internal
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {P : Type u} [Preorder P] {J K : Type u} {r : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "N" => Name B
local notation "V" => DeltaCount.Stage r
local notation "L" => (ordLabel r.ord)
local notation "M" => BooleanSimpleGraph B V
variable {c d : PosetRO P}

variable {m : Mode r} {X Y : Graph P r}
variable {f g : DeltaCount.Stage r → DeltaCount.Stage r → PosetRO P}

theorem reverse_cut {G H : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage r)}
    {x v : DeltaCount.Stage r} (h : ReverseNeighbors d G H x v) (le : c ≤ d) :
    ReverseNeighbors c G H x v := by
  obtain ⟨a,ht,hi,hu⟩ := h
  exact ⟨a,fun y => (inf_le_inf le le_rfl).trans (ht y),
    fun y z t ne => bot_unique ((inf_le_inf (inf_le_inf le le_rfl) le_rfl).trans (hi y z t ne).le),
    fun y z t ne => bot_unique ((inf_le_inf (inf_le_inf le le_rfl) le_rfl).trans (hu y z t ne).le)⟩

theorem Mode.Preserves.cut {G H : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage r)}
    (h : m.Preserves d G H f) (le : c ≤ d) (sub : ∀ x i, c ⊓ g x i ≤ f x i) :
    m.Preserves c G H g := by
  have piece (x i : V) : c ⊓ g x i ≤ d ⊓ f x i :=
    le_inf (inf_le_left.trans le) (sub x i)
  have both (x y i j : V) : c ⊓ g x i ⊓ g y j ≤ d ⊓ f x i ⊓ f y j :=
    le_inf (inf_le_left.trans (piece x i))
      ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans (sub y j))
  exact ⟨fun x i j ne => bot_unique ((both x x i j).trans (h.unique x i j ne).le),
    fun x y i ne => bot_unique ((both x y i i).trans (h.inj x y i ne).le),
    fun x y i j => Plain.subcontext (both x y i j) (h.signs x y i j),
    fun v x i => reverse_cut (h.reverse v x i) (piece x i),
    fun v x y i j n => Plain.subcontext (both x y i j) (h.paths v x y i j n)⟩

def rows (X Y : Graph P r) (c : B) (E : N) (x i : V) : B :=
  c ⊓ X.pts.live x ⊓ Y.pts.live i ⊓ mem (pair (X.pts.val x) (Y.pts.val i)) E

def relation (X Y : Graph P r) (f : V → V → B) : N :=
  .sup (V × V) (fun p => pair (X.pts.val p.1) (Y.pts.val p.2)) (fun p => f p.1 p.2)

def Supported (c : B) (X Y : Graph P r) (f : V → V → B) : Prop :=
  ∀ x i, f x i ≤ c ⊓ X.pts.live x ⊓ Y.pts.live i

theorem rows_exact (hf : Supported c X Y f) :
    rows X Y c (relation X Y f) = f := by
  funext x i
  unfold rows
  change _ ⊓ (⨆ p : V × V, f p.1 p.2 ⊓ beq (pair (X.pts.val x) (Y.pts.val i))
    (pair (X.pts.val p.1) (Y.pts.val p.2))) = _
  apply le_antisymm
  · rw [inf_iSup_eq]
    apply iSup_le
    rintro ⟨y,j⟩
    dsimp only
    rw [canonicalPair_beq_eq]
    by_cases e : x = y
    · subst y
      by_cases a : i = j
      · subst j
        exact inf_le_right.trans inf_le_left
      · apply le_trans _ ((Y.pts.sep i j a).trans bot_le)
        exact le_inf (le_inf (inf_le_left.trans inf_le_right)
            (inf_le_right.trans (inf_le_left.trans ((hf x j).trans inf_le_right))))
          (inf_le_right.trans (inf_le_right.trans inf_le_right))
    · apply le_trans _ ((X.pts.sep x y e).trans bot_le)
      exact le_inf (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right))
          (inf_le_right.trans (inf_le_left.trans ((hf y j).trans (inf_le_left.trans inf_le_right)))))
        (inf_le_right.trans (inf_le_right.trans inf_le_left))
  · exact le_inf (hf x i) (le_iSup_of_le (x,i) (by dsimp only; rw [beq_refl,inf_top_eq]))

/-- The value of the embedding on arbitrary input and output names. -/
theorem relation_mem (X Y : Graph P r) (a b : N) (f : V → V → B) :
    mem (pair a b) (relation X Y f) =
      ⨆ x, ⨆ i, f x i ⊓ beq a (X.pts.val x) ⊓ beq b (Y.pts.val i) := by
  change (⨆ p : V × V, f p.1 p.2 ⊓ beq (pair a b)
    (pair (X.pts.val p.1) (Y.pts.val p.2))) = _
  rw [iSup_prod]
  simp only [canonicalPair_beq_eq,inf_assoc]

/-- Relational satisfaction at c, using full W-name witnesses.
Equality to the reconstructed relation excludes stray pairs. -/
def Embeds (m : Mode r) (c : B) (X Y : Graph P r) : Prop :=
  ∃ E : N, let f := rows X Y c E
           c ≤ beq E (relation X Y f) ∧
           (∀ x, c ⊓ X.pts.live x ≤ ⨆ i, f x i) ∧
           m.Preserves c X.mat Y.mat f

theorem Embeds.fullSource (h : Embeds m c X Y) (hX : ∀ x, c ≤ X.pts.live x) :
    ∃ f, m.sends c X.mat Y.mat f := by
  obtain ⟨E,_,ht,hf⟩ := h
  exact ⟨rows X Y c E,fun x => (le_inf le_rfl (hX x)).trans (ht x),hf⟩

theorem Embeds.fullTarget (h : m.sends c X.mat Y.mat f) (hY : ∀ i, c ≤ Y.pts.live i) :
    Embeds m c X Y := by
  let g (x i : V) := c ⊓ X.pts.live x ⊓ f x i
  have hg : Supported c X Y g := fun x i =>
    le_inf inf_le_left (inf_le_left.trans (inf_le_left.trans (hY i)))
  refine ⟨relation X Y g,?_⟩
  dsimp only
  rw [rows_exact hg,beq_refl]
  refine ⟨le_top,?_,h.2.cut le_rfl (fun _ _ => inf_le_right.trans inf_le_right)⟩
  intro x
  unfold g
  rw [← inf_iSup_eq]
  exact le_inf le_rfl (inf_le_left.trans (h.1 x))

/-- Internal graph-class membership. The cap bounds are local partial
enumerations of live neighborhoods. Acyclicity tests all finite sets.
For a diameter-three guest a bijective listing is required. -/
def Guest (m : Mode r) (X : Graph P r) (c : B) : Prop :=
  c ≤ X.zone ∧ m.accepts false X.mat c ∧ (m.exactSize → ∀ x, c ≤ X.pts.live x)

def Receives (m : Mode r) (F : Family r J d) : Prop :=
  (∀ i, m.accepts true (F.values i).mat (F.idx.live i)) ∧
    ∀ (X : Graph P r) (c : B), Guest m X c →
      ∀ p : P, condition p ≤ d → condition p ≤ c →
        ∃ q ≤ p, ∃ i, condition q ≤ F.idx.live i ∧
          Embeds m (condition q) X (F.values i)

def Satisfies (m : Mode r) (d : B) (U T : N) (J : Type u) : Prop :=
  ∃ F : Family r J d, F.domain = U ∧ F.relation = T ∧ Receives m F

def HasFamily (m : Mode r) (J : Type u) (d : B) : Prop :=
  ∃ U T : N, Satisfies m d U T J

def DenseMatrices (m : Mode r) (J : Type u) (d : B) : Prop :=
  ∃ H : J → M, (∀ j, m.accepts true (H j) d) ∧
    ∀ G : M, ∀ c : B, m.accepts false G c → ∀ p : P, condition p ≤ d → condition p ≤ c →
      ∃ q ≤ p, ∃ j, ∃ f, m.sends (condition q) G (H j) f

theorem extract (h : HasFamily m J d) : DenseMatrices m J d := by
  obtain ⟨_,_,F,_,_,hh,hall⟩ := h
  refine ⟨fun j => (F.values j).mat,fun j => m.host_change (hh j) d,?_⟩
  intro G a ha p pd pa
  have guest : Guest m (full G) a := ⟨le_top,ha,fun _ _ => le_top⟩
  obtain ⟨q,hq,j,_,e⟩ := hall (full G) a guest p pd pa
  exact ⟨q,hq,j,e.fullSource (fun _ => le_top)⟩

theorem internalize (lab : J → PSet.{u}) (hl : ∀ i j, PSet.Equiv (lab i) (lab j) → i = j)
    (h : DenseMatrices m J d) : HasFamily m J d := by
  obtain ⟨H,hh,hall⟩ := h
  let F := bundle (checkedList lab hl d) (fun j => full (H j)) (fun _ => le_top)
  refine ⟨F.domain,F.relation,F,rfl,rfl,hh,?_⟩
  intro X a hx p pd pa
  obtain ⟨q,hq,j,f,hf⟩ := hall X.mat a hx.2.1 p pd pa
  exact ⟨q,hq,j,(condition_mono hq).trans pd,
    Embeds.fullTarget (X := X) (Y := full (H j)) hf (fun _ => le_top)⟩

end MixedBV.Internal
end
