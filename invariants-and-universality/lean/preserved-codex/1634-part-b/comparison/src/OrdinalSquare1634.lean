import Named1634

/-!
§16.3.4(b). Comparison between the singleton list on the two faces
and an ordinal matrix with Boolean-valued entries and labels. The
first matrix label belongs to slot one, which omits the second input.
-/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634
open Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}}

def ordinalSquare (κ : Cardinal.{u}) (B : Type u) [CompleteBooleanAlgebra B] : B :=
  ⨆ G : C κ → C κ → Index B (C κ), ⨅ A : C κ → C κ → Index B (C κ),
    ⨆ f : C κ → Index B (C κ), ⨆ g : C κ → Index B (C κ),
      ⨅ i, ⨅ j, ⨅ x, ⨅ y, ((f i).piece x ⊓ (g j).piece y) ⇨ (G x y).agree (A i j)

namespace OrdinalMatrix

abbrev Slot : Type u := ULift.{u} (Fin 2)

def point (i j : C κ) : (faces 1 κ).Entry :=
  ⟨PUnit.unit, fun a => if a = 0 then i else j⟩

def row (i : C κ) : (faces 1 κ).Key := ⟨⟨1⟩, fun _ => i⟩
def col (j : C κ) : (faces 1 κ).Key := ⟨⟨0⟩, fun _ => j⟩

theorem row_eq (i j : C κ) : (faces 1 κ).key (point i j) ⟨1⟩ = row i := by
  refine congrArg (fun t : Fin 1 → C κ => (⟨⟨1⟩,t⟩ : (faces 1 κ).Key))
    (show (1 : Fin 2).removeNth (point i j).2 = fun _ => i from ?_)
  funext a
  rw [Subsingleton.elim a 0]
  rfl

theorem col_eq (i j : C κ) : (faces 1 κ).key (point i j) ⟨0⟩ = col j := by
  refine congrArg (fun t : Fin 1 → C κ => (⟨⟨0⟩,t⟩ : (faces 1 κ).Key))
    (show (0 : Fin 2).removeNth (point i j).2 = fun _ => j from ?_)
  funext a
  rw [Subsingleton.elim a 0]
  rfl

theorem all_points (t : (faces 1 κ).Entry) : ∃ i j, t = point i j := by
  rcases t with ⟨⟨⟩,v⟩
  refine ⟨v 0, v 1, congrArg
    (fun s : Fin 2 → C κ => (⟨PUnit.unit,s⟩ : (faces 1 κ).Entry)) ?_⟩
  funext a
  cases a using Fin.cases with
  | zero => rfl
  | succ b => rw [Subsingleton.elim b 0]; rfl

def args (x y : C κ) (s : Slot.{u}) := if s.down = 0 then y else x

theorem by_slots (R : Slot.{u} → Prop) (h₀ : R ⟨0⟩) (h₁ : R ⟨1⟩) : ∀ a, R a := by
  rintro ⟨a⟩
  cases a using Fin.cases with
  | zero => exact h₀
  | succ b => rw [Subsingleton.elim b 0]; exact h₁

def call (B : Type u) [CompleteBooleanAlgebra B] (x y : C κ) (s : Slot.{u}) :=
  checked B (args x y s)

theorem call_typed (B : Type u) [CompleteBooleanAlgebra B] (x y : C κ) :
    (⊤ : B) ≤ tupleType κ (call B x y) :=
  le_iInf fun s => (checkedRoster_mem_at κ.ord (args x y s)).ge

/-- Read the output of a decoder on a pair of checked ordinals,
completing the output partition off the current Boolean context. -/
theorem matrix_entry (d : C κ) {p : B} {D : Name B}
    (hD : p ≤ decoderTruth Slot κ D) (x y : C κ) :
    ∃ g : Index B (C κ), p ≤ atTuple D (call B x y) (denote g) := by
  let t := call B x y
  let T (z : Name B) := mem z (check (ordPreset κ.ord)) ⊓ atTuple D t z
  have h : p ≤ ⨆ z, T z :=
    ((le_inf le_rfl (le_top.trans (call_typed B x y))).trans
      (le_himp_iff.mp (hD.trans (iInf_le _ t)))).trans inf_le_left
  have ht : ∀ z w, beq z w ⊓ T z ≤ T w := by
    intro z w
    exact le_inf ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans
      (mem_congr_item _ _ _))
      (transport (le_top.trans (beq_refl _).ge) (fun _ => le_top.trans (beq_refl _).ge)
        inf_le_left (inf_le_right.trans inf_le_right))
  obtain ⟨z,hz⟩ := Raw.maximum T ht
  have hv := h.trans_eq hz.symm
  exact ⟨complete d p z (hv.trans inf_le_left),
    transport (le_top.trans (beq_refl _).ge) (fun _ => le_top.trans (beq_refl _).ge)
      (complete_at d _ _ _) (hv.trans inf_le_right)⟩

def single : C (1 : Cardinal.{u}) := Classical.choice (Cardinal.nonempty_ord_toType one_ne_zero)

theorem single_eq (j : C (1 : Cardinal.{u})) : j = single :=
  (le_one_iff_subsingleton.mp (mk_ord_toType 1).le).elim _ _


abbrev Mat (κ : Cardinal.{u}) (B : Type u) [CompleteBooleanAlgebra B] :=
  C κ → C κ → Index B (C κ)

abbrev Lab (κ : Cardinal.{u}) (B : Type u) [CompleteBooleanAlgebra B] :=
  C κ → Index B (C κ)

def valid (G A : Mat κ B) (f g : Lab κ B) : B :=
  ⨅ i, ⨅ j, ⨅ x, ⨅ y, ((f i).piece x ⊓ (g j).piece y) ⇨ (G x y).agree (A i j)

def target (A : Mat κ B) (t : (faces 1 κ).Entry) := denote (A (t.2 0) (t.2 1))

def dec (κ : Cardinal.{u}) (L : Name B) :=
  Raw.read L (single.{u},(PUnit.unit : (faces 1 κ).decoder))

theorem witness_matrix (d : C κ) {L H : Name B} {p : B} {A G : Mat κ B}
    (hD : p ≤ decoderTruth Slot κ (dec κ L))
    (hG : ∀ x y, p ≤ atTuple (dec κ L) (call B x y) (denote (G x y)))
    (hw : p ≤ (faces 1 κ).witness κ L (graph (target A)) single H) :
    p ≤ ⨆ f : Lab κ B, ⨆ g : Lab κ B, valid G A f g := by
  have hH := hw.trans inf_le_left
  let w := array d hH
  let f (i : C κ) := w (row i)
  let g (j : C κ) := w (col j)
  refine le_iSup_of_le f (le_iSup_of_le g (le_iInf fun i => le_iInf fun j =>
    le_iInf fun x => le_iInf fun y => le_himp_iff.mpr ?_))
  let r := p ⊓ ((f i).piece x ⊓ (g j).piece y)
  have hr : r ≤ p := inf_le_left
  let t := point i j
  have he (k : (faces 1 κ).Key) (c : C κ) (h : r ≤ (w k).piece c) :
      r ≤ beq (Raw.read H k) (checked B c) :=
    (le_inf (hr.trans (array_at d hH k)) (h.trans_eq (denote_at (w k) c).symm)).trans
      (beq_trans _ _ _)
  have hi : ∀ s : Slot.{u},
      r ≤ beq (Raw.read H ((faces 1 κ).key t s)) (call B x y s) := by
    refine by_slots _ ?_ ?_
    · unfold t
      rw [col_eq]
      exact he _ y (inf_le_right.trans inf_le_right)
    · unfold t
      rw [row_eq]
      exact he _ x (inf_le_right.trans inf_le_left)
  have ho : r ≤ atTuple (dec κ L) (call B x y) (denote (A i j)) :=
    transport (le_top.trans (beq_refl _).ge) hi
      (le_top.trans (graph_read (target A) t).ge)
      (hr.trans ((hw.trans inf_le_right).trans (iInf_le _ t)))
  rw [← denote_agree]
  exact decoder_unique (hr.trans hD) (le_top.trans (call_typed B x y))
    (hr.trans (hG x y)) ho

end OrdinalMatrix
open OrdinalMatrix

/-- Extract one fixed ordinal matrix. The two families of labels
can be names, even for targets not equal to any ground matrix. -/
theorem listTruth_to_ordinalSquare (B : Type u) [CompleteBooleanAlgebra B]
    (hκ : ℵ₀ ≤ κ) :
    (faces 1 κ).listTruth B κ (1 : Cardinal.{u}).ord ≤ ordinalSquare κ B := by
  refine iSup_le fun L => ?_
  let p := (faces 1 κ).coversTruth κ (1 : Cardinal.{u}).ord L
  have hD : p ≤ decoderTruth Slot κ (dec κ L) :=
    (((show p ≤ (faces 1 κ).listType κ (1 : Cardinal.{u}).ord L from inf_le_left).trans
      inf_le_right).trans (iInf_le _ single)).trans (iInf_le _ PUnit.unit)
  choose G hG using matrix_entry (zeroColor hκ) hD
  refine le_iSup_of_le G (le_iInf fun A => ?_)
  have ht : typed (faces 1 κ).Entry κ (graph (target A)) = ⊤ :=
    graph_typed _ (fun _ => denote_mem _)
  have h : p ≤ ⨆ j : C (1 : Cardinal.{u}), ⨆ H,
      (faces 1 κ).witness κ L (graph (target A)) j H :=
    (le_inf le_rfl (le_top.trans ht.ge)).trans
      (le_himp_iff.mp ((show p ≤ _ from inf_le_right).trans (iInf_le _ _)))
  refine (le_inf le_rfl h).trans ?_
  rw [inf_iSup_eq]
  refine iSup_le fun j => ?_
  rw [single_eq j, inf_iSup_eq]
  exact iSup_le fun H => witness_matrix (zeroColor hκ) (L := L) (H := H) (A := A)
    (inf_le_left.trans hD) (fun x y => inf_le_left.trans (hG x y)) inf_le_right

#print axioms IU1634.listTruth_to_ordinalSquare

namespace OrdinalMatrix

def listEntry (d : C κ) (G : Mat κ B)
    (_ : C (1 : Cardinal.{u}) × (faces 1 κ).decoder) : Name B :=
  interpolate d (fun z : Slot.{u} → C κ => G (z ⟨1⟩) (z ⟨0⟩))

def namedList (d : C κ) (G : Mat κ B) := graph (listEntry d G)

theorem namedList_typed (d : C κ) (G : Mat κ B) :
    (faces 1 κ).listType κ (1 : Cardinal.{u}).ord (namedList d G) = ⊤ := by
  exact top_unique (le_inf (Raw.family_graph (listEntry d G)).1.ge
    (le_iInf fun j => le_iInf fun k =>
      (interpolate_typed d (fun z : Slot.{u} → C κ => G (z ⟨1⟩) (z ⟨0⟩)) _
        (graph_read (listEntry d G) (j,k))).ge))

def labels (f g : Lab κ B) (k : (faces 1 κ).Key) : Index B (C κ) :=
  if k.1.down = 0 then g (k.2 0) else f (k.2 0)

theorem matrix_witness (d : C κ) {p q : B} {A : Name B} {G : Mat κ B} {f g : Lab κ B}
    (ht : p ≤ typed (faces 1 κ).Entry κ A)
    (hq : q ≤ p) (hv : q ≤ valid G (fun i j => array d ht (point i j)) f g) :
    q ≤ (faces 1 κ).witness κ (namedList d G) A single
      (graph (fun k => denote (labels f g k))) := by
  let W := fun k => denote (labels f g k)
  refine le_inf (le_top.trans (graph_typed W (fun _ => denote_mem _)).ge) (le_iInf fun t => ?_)
  obtain ⟨i,j,rfl⟩ := all_points t
  let a := point i j
  have split : q = ⨆ x, ⨆ y, q ⊓ ((f i).piece x ⊓ (g j).piece y) := by
    simp only [← inf_iSup_eq, Index.total, inf_top_eq]
  rw [split]
  refine iSup_le fun x => iSup_le fun y => ?_
  let r := q ⊓ ((f i).piece x ⊓ (g j).piece y)
  have hxy : r ≤ (G x y).agree (array d ht a) :=
    le_himp_iff.mp ((((hv.trans (iInf_le _ i)).trans (iInf_le _ j)).trans
      (iInf_le _ x)).trans (iInf_le _ y))
  have he (k : (faces 1 κ).Key) (c : C κ) (h : r ≤ (labels f g k).piece c) :
      r ≤ beq (checked B c) (Raw.read (graph W) k) := by
    rw [beq_symm]
    exact (le_inf (le_top.trans (graph_read W k).ge)
      (h.trans_eq (denote_at (labels f g k) c).symm)).trans (beq_trans _ _ _)
  have hi : ∀ s : Slot.{u},
      r ≤ beq (call B x y s) (Raw.read (graph W) ((faces 1 κ).key a s)) := by
    refine by_slots _ ?_ ?_
    · unfold a
      rw [col_eq]
      exact he _ y (inf_le_right.trans inf_le_right)
    · unfold a
      rw [row_eq]
      exact he _ x (inf_le_right.trans inf_le_left)
  have ho : r ≤ beq (denote (G x y)) (Raw.read A a) := by
    rw [← denote_agree] at hxy
    exact (le_inf hxy ((inf_le_left.trans hq).trans ((array_at d ht a).trans_eq
      (beq_symm _ _)))).trans (beq_trans _ _ _)
  exact transport (le_top.trans ((graph_read (listEntry d G) (single,PUnit.unit)).ge.trans_eq
    (beq_symm _ _))) hi ho
    (le_top.trans (interpolate_ground d
      (fun z : Slot.{u} → C κ => G (z ⟨1⟩) (z ⟨0⟩)) (args x y)).ge)

end OrdinalMatrix

/-- Conversely interpolate the matrix at every tuple of ordinal names.
The two label functions are then the two parts of a single named graph. -/
theorem ordinalSquare_to_listTruth (B : Type u) [CompleteBooleanAlgebra B]
    (hκ : ℵ₀ ≤ κ) :
    ordinalSquare κ B ≤ (faces 1 κ).listTruth B κ (1 : Cardinal.{u}).ord := by
  let d := zeroColor hκ
  refine iSup_le fun G => le_iSup_of_le (namedList d G)
    (le_inf (le_top.trans (namedList_typed d G).ge) (le_iInf fun A => le_himp_iff.mpr ?_))
  let p := typed (faces 1 κ).Entry κ A
  let M (i j : C κ) := array d (le_refl p) (point i j)
  have ha : (⨅ T : Mat κ B, ⨆ f, ⨆ g, valid G T f g) ≤ ⨆ f, ⨆ g, valid G M f g :=
    iInf_le _ M
  apply (inf_le_inf_right p ha).trans
  rw [iSup_inf_eq]
  refine iSup_le fun f => ?_
  rw [iSup_inf_eq]
  exact iSup_le fun g => le_iSup_of_le single (le_iSup_of_le
    (graph (fun k => denote (labels f g k)))
    (matrix_witness d (le_refl p) inf_le_right inf_le_left))

theorem listTruth_eq_ordinalSquare (B : Type u) [CompleteBooleanAlgebra B]
    (hκ : ℵ₀ ≤ κ) :
    (faces 1 κ).listTruth B κ (1 : Cardinal.{u}).ord = ordinalSquare κ B :=
  le_antisymm (listTruth_to_ordinalSquare B hκ) (ordinalSquare_to_listTruth B hκ)

end IU1634
end

#print axioms IU1634.ordinalSquare_to_listTruth
#print axioms IU1634.listTruth_eq_ordinalSquare
