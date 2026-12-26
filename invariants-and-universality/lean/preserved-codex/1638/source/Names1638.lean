import API1638
import Reduction1638

/-! §16.3.8. Identify partition tables and label maps with actual W-names
on the fixed ground keys of §16.3.1. The Boolean condition is unchanged
when restricting or totalizing a graph. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1638
open Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU.Root.Packing
universe u
variable {B X Y : Type u} [CompleteBooleanAlgebra B]
    {a b d τ : Cardinal.{u}} {r : ℕ} {p : B}

/-- The graph of the named table on the checked tuple domain. -/
def asGraph (A : Named B r a (Slot d)) : Name B :=
  graph (fun x => denote (A x))

theorem asGraph_typed (A : Named B r a (Slot d)) :
    typed (Fin r → Slot a) d (asGraph A) = ⊤ :=
  graph_typed (fun x => denote (A x)) (fun x => denote_mem (A x))

theorem asGraph_at (A : Named B r a (Slot d)) (x : Fin r → Slot a) :
    beq (Raw.read (asGraph A) x) (denote (A x)) = ⊤ :=
  graph_read (fun y => denote (A y)) x

/-- The exact truth of the cell is its membership value in the graph. -/
theorem asGraph_cell (A : Named B r a (Slot d)) (x : Fin r → Slot a) (z : Slot d) :
    Raw.atKey (asGraph A) x (checked B z) = (A x).piece z := by
  rw [show Raw.atKey (asGraph A) x (checked B z) = beq (checked B z) (denote (A x))
        from namedFamilyGraph_read Raw.label (fun y => denote (A y)) Raw.label_inj x _,
    beq_symm]
  exact denote_at (A x) z

/-- Local typing controls the graph on its stated domain. No assertion
is made about extra pairs with other keys in the original name. -/
theorem named_of_typed (z : Slot d) {D : Name B}
    (h : p ≤ typed (Fin r → Slot a) d D) :
    ∃ A : Named B r a (Slot d),
      p ≤ beq (graph (fun x : Fin r → Slot a => Raw.read D x)) (asGraph A) ∧
      ∀ x : Fin r → Slot a, p ≤ beq (Raw.read D x) (denote (A x)) :=
  ⟨array z h, array_graph z h, array_at z h⟩

/-- Each position and argument is a single key in the label map. -/
def labelGraph (f : Labels B r a b) : Name B :=
  graph (fun k : Fin r × Slot a => denote (f k.1 k.2))

theorem labelGraph_typed (f : Labels B r a b) :
    typed (Fin r × Slot a) b (labelGraph f) = ⊤ :=
  graph_typed (fun k : Fin r × Slot a => denote (f k.1 k.2))
    (fun k => denote_mem (f k.1 k.2))

theorem labelGraph_at (f : Labels B r a b) (i : Fin r) (x : Slot a) :
    beq (Raw.read (labelGraph f) (i,x)) (denote (f i x)) = ⊤ :=
  graph_read (fun k : Fin r × Slot a => denote (f k.1 k.2)) (i,x)

theorem labels_of_typed (z : Slot b) {F : Name B}
    (h : p ≤ typed (Fin r × Slot a) b F) :
    ∃ f : Labels B r a b, ∀ i x, p ≤ beq (Raw.read F (i,x)) (denote (f i x)) :=
  ⟨fun i x => array z h (i,x), fun i x => array_at z h (i,x)⟩

/-- A finite tuple of ordinal names is decided as a whole on a dense
set, even if no one ground tuple is forced by the initial condition. -/
theorem tuple_name_total [Nonempty (Slot b)] (g : Fin r → Index B (Slot b)) :
    (⨆ t : Fin r → Slot b, ⨅ i, beq (denote (g i)) (checked B (t i))) = ⊤ := by
  simp only [checked, denote_at]
  exact tuple_total g

/-- Precisely the same condition and the same labelled tuple occur on
the two sides. The equation involves Boolean equality of actual names. -/
theorem reads_iff_beq {H : Named B r b (Slot d)} {A : Named B r a (Slot d)}
    {f : Labels B r a b} :
    Reads p H A f ↔ ∀ (x : Fin r → Slot a) (t : Fin r → Slot b),
      p ⊓ (⨅ i, beq (denote (f i (x i))) (checked B (t i))) ≤
        beq (denote (A x)) (denote (H t)) := by
  simp only [checked, denote_at]
  constructor
  · intro h x t
    let q := p ⊓ ⨅ i, (f i (x i)).piece (t i)
    change q ≤ _
    rw [denote_agree, Index.agree]
    calc
      q = ⨆ z, q ⊓ (A x).piece z := by rw [← inf_iSup_eq, Index.total, inf_top_eq]
      _ ≤ _ := iSup_mono fun z => le_inf inf_le_right
        (h x t z _ (inf_le_left.trans inf_le_left)
          (fun i => inf_le_left.trans (inf_le_right.trans (iInf_le _ i))) inf_le_right)
  · intro h x t z q hq hf hz
    have he := (le_inf hq (le_iInf hf)).trans (h x t)
    rw [← denote_at (A x) z] at hz
    rw [← denote_at (H t) z]
    exact (le_inf (he.trans_eq (beq_symm _ _)) hz).trans (beq_trans _ _ _)

/-- The binary palette has exactly the checked two ordinal slots. -/
def bitSlotEquiv : Bitslot.{u} ≃ Slot (2 : Cardinal.{u}) :=
  Classical.choice (Cardinal.eq.mp (by rw [mk_ord_toType]; simp))

theorem budget_relabel (e : X ≃ Y) (h : Budget p r a b X τ) : Budget p r a b Y τ := by
  obtain ⟨J,hJ,H,hH⟩ := h
  refine ⟨J,hJ,fun j t => recolorIndex e (H j t),?_⟩
  intro A q hq hqp
  obtain ⟨j,f,s,hs,hsq,hf⟩ := hH (fun x => recolorIndex e.symm (A x)) q hq hqp
  refine ⟨j,f,s,hs,hsq,?_⟩
  intro x t z v hv ht hz
  exact le_iSup_of_le ⟨e.symm z,e.apply_symm_apply z⟩
    (hf x t (e.symm z) v hv ht (le_iSup_of_le ⟨z,rfl⟩ hz))

theorem budget_bits_iff :
    Budget p r a b Bitslot.{u} τ ↔ Budget p r a b (Slot 2) τ :=
  ⟨budget_relabel bitSlotEquiv, budget_relabel bitSlotEquiv.symm⟩

theorem U_bits_eq (p : B) (r : ℕ) (a b : Cardinal.{u}) :
    U p r a b Bitslot.{u} = U p r a b (Slot 2) :=
  congrArg sInf (Set.ext fun _ => budget_bits_iff)

section WNames
variable {J : Type u}

/-- One label graph F for every position and argument. The list L is
flattened on pairs (host index, tuple), as in §16.3.1. -/
def Wwitness (r : ℕ) (a b : Cardinal.{u}) (L D : Name B) (j : J) (F : Name B) : B :=
  typed (Fin r × Slot a) b F ⊓
    ⨅ x : Fin r → Slot a, ⨅ t : Fin r → Slot b,
      (⨅ i : Fin r, beq (Raw.read F (i,x i)) (checked B (t i))) ⇨
        beq (Raw.read D x) (Raw.read L (j,t))

/-- Boolean quantification over all target names, all label names and
the indices of the same host list. The latter two joins lie outside
the meet over all target cells. -/
def Wcovers (J : Type u) (r : ℕ) (a b d : Cardinal.{u}) (L : Name B) : B :=
  typed (J × (Fin r → Slot b)) d L ⊓
    ⨅ D : Name B, typed (Fin r → Slot a) d D ⇨
      ⨆ j : J, ⨆ F : Name B, Wwitness r a b L D j F

def WBudget (p : B) (r : ℕ) (a b d τ : Cardinal.{u}) : Prop :=
  ∃ J : Type u, #J ≤ τ ∧ ∃ L : Name B, p ≤ Wcovers J r a b d L

private theorem chain {x y z : Name B} (h : p ≤ beq x y) (k : p ≤ beq y z) :
    p ≤ beq x z :=
  (le_inf h k).trans (beq_trans _ _ _)

theorem reads_iff_Wwitness {L D F : Name B} {j : J}
    {H : Named B r b (Slot d)} {A : Named B r a (Slot d)} {f : Labels B r a b}
    (hL : ∀ t : Fin r → Slot b, p ≤ beq (Raw.read L (j,t)) (denote (H t)))
    (hD : ∀ x : Fin r → Slot a, p ≤ beq (Raw.read D x) (denote (A x)))
    (hF : ∀ i x, p ≤ beq (Raw.read F (i,x)) (denote (f i x)))
    (ht : p ≤ typed (Fin r × Slot a) b F) :
    Reads p H A f ↔ p ≤ Wwitness r a b L D j F := by
  rw [reads_iff_beq]
  constructor
  · intro h
    refine le_inf ht (le_iInf fun x => le_iInf fun t => le_himp_iff.mpr ?_)
    refine chain (inf_le_left.trans (hD x))
      (chain (le_trans ?_ (h x t)) (inf_le_left.trans ((hL t).trans_eq (beq_symm _ _))))
    exact le_inf inf_le_left (le_iInf fun i =>
      chain (inf_le_left.trans ((hF i (x i)).trans_eq (beq_symm _ _)))
        (inf_le_right.trans (iInf_le _ i)))
  · intro h x t
    have he := le_himp_iff.mp (((h.trans inf_le_right).trans (iInf_le _ x)).trans (iInf_le _ t))
    refine chain (inf_le_left.trans ((hD x).trans_eq (beq_symm _ _)))
      (chain (le_trans ?_ he) (inf_le_left.trans (hL t)))
    exact le_inf inf_le_left (le_iInf fun i =>
      chain (inf_le_left.trans (hF i (x i))) (inf_le_right.trans (iInf_le _ i)))

private theorem le_of_dense {c y : B}
    (h : ∀ q : B, ⊥ < q → q ≤ c → ∃ s : B, ⊥ < s ∧ s ≤ q ∧ s ≤ y) : c ≤ y := by
  by_contra hn
  have hp : ⊥ < c ⊓ yᶜ := by
    apply bot_lt_iff_ne_bot.mpr
    intro he
    exact hn ((le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr he)).trans_eq (compl_compl _))
  obtain ⟨s,hs,hsq,hsy⟩ := h _ hp inf_le_left
  exact hs.not_ge ((le_inf hsy (hsq.trans inf_le_right)).trans_eq inf_compl_eq_bot)

/-- Complete equivalence on each Boolean condition. The forward direction
constructs one W-name for the entire list. In the reverse direction the
same index and all the labels are read on one positive refinement. -/
theorem budget_iff_WBudget (b₀ : Slot b) (d₀ : Slot d) :
    Budget p r a b (Slot d) τ ↔ WBudget p r a b d τ := by
  constructor
  · rintro ⟨J,hJ,H,hH⟩
    let v (k : J × (Fin r → Slot b)) := denote (H k.1 k.2)
    let L := graph v
    have ht : typed (J × (Fin r → Slot b)) d L = ⊤ :=
      graph_typed v (fun k => denote_mem (H k.1 k.2))
    refine ⟨J,hJ,L,le_inf (le_top.trans ht.ge) (le_iInf fun D => le_himp_iff.mpr ?_)⟩
    apply le_of_dense
    intro q hq hqp
    obtain ⟨A,_,hA⟩ := named_of_typed d₀ (hqp.trans inf_le_right)
    obtain ⟨j,f,s,hs,hsq,hf⟩ := hH A q hq (hqp.trans inf_le_left)
    refine ⟨s,hs,hsq,le_iSup_of_le j (le_iSup_of_le (labelGraph f) ?_)⟩
    exact (reads_iff_Wwitness
      (fun t => le_top.trans (graph_read v (j,t)).ge)
      (fun x => hsq.trans (hA x))
      (fun i x => le_top.trans (labelGraph_at f i x).ge)
      (le_top.trans (labelGraph_typed f).ge)).mp hf
  · rintro ⟨J,hJ,L,hL⟩
    let H (j : J) : Named B r b (Slot d) :=
      fun t => array d₀ (hL.trans inf_le_left) (j,t)
    refine ⟨J,hJ,H,?_⟩
    intro A q hq hqp
    let D := asGraph A
    have he := le_himp_iff.mp ((hL.trans inf_le_right).trans (iInf_le _ D))
    have hr := (le_inf hqp (le_top.trans (asGraph_typed A).ge)).trans he
    obtain ⟨j,hj⟩ := positivePiece hq hr
    obtain ⟨F,hF⟩ := positivePiece hj inf_le_right
    let s := q ⊓ (⨆ F : Name B, Wwitness r a b L D j F) ⊓ Wwitness r a b L D j F
    have hsq : s ≤ q := inf_le_left.trans inf_le_left
    have hs : s ≤ Wwitness r a b L D j F := inf_le_right
    obtain ⟨f,hf⟩ := labels_of_typed b₀ (hs.trans inf_le_left)
    refine ⟨j,f,s,hF,hsq,?_⟩
    exact (reads_iff_Wwitness
      (fun t => (hsq.trans hqp).trans (array_at d₀ (hL.trans inf_le_left) (j,t)))
      (fun x => le_top.trans (asGraph_at A x).ge) hf (hs.trans inf_le_left)).mpr hs

/-- Even for locally typed W-name tuples, the checked branches have
the entire required truth value. -/
theorem tuple_typed_total (b₀ : Slot b) {t : Fin r → Name B}
    (ht : ∀ i, p ≤ mem (t i) (check (ordPreset b.ord))) :
    p ≤ ⨆ v : Fin r → Slot b, ⨅ i, beq (t i) (checked B (v i)) := by
  let _ : Nonempty (Slot b) := ⟨b₀⟩
  let g (i : Fin r) := complete b₀ p (t i) (ht i)
  calc
    p = ⨆ v : Fin r → Slot b, p ⊓ (⨅ i, beq (denote (g i)) (checked B (v i))) := by
      rw [← inf_iSup_eq, tuple_name_total g, inf_top_eq]
    _ ≤ _ := iSup_mono fun v => le_iInf fun i =>
      chain (inf_le_left.trans (complete_at b₀ p (t i) (ht i))) (inf_le_right.trans (iInf_le _ i))

def WU (p : B) (r : ℕ) (a b d : Cardinal.{u}) : Cardinal.{u} :=
  sInf {τ | WBudget p r a b d τ}

theorem U_eq_WU (b₀ : Slot b) (d₀ : Slot d) : U p r a b (Slot d) = WU p r a b d :=
  congrArg sInf (Set.ext fun _ => budget_iff_WBudget b₀ d₀)

theorem U_bits_eq_WU (b₀ : Slot b) : U p r a b Bitslot.{u} = WU p r a b 2 :=
  (U_bits_eq p r a b).trans (U_eq_WU b₀ (bitSlotEquiv ⟨false⟩))

end WNames

end IU1638
end

#print axioms IU1638.asGraph_typed
#print axioms IU1638.asGraph_at
#print axioms IU1638.asGraph_cell
#print axioms IU1638.named_of_typed
#print axioms IU1638.labelGraph_typed
#print axioms IU1638.labelGraph_at
#print axioms IU1638.labels_of_typed
#print axioms IU1638.tuple_name_total
#print axioms IU1638.reads_iff_beq
#print axioms IU1638.bitSlotEquiv
#print axioms IU1638.budget_relabel
#print axioms IU1638.budget_bits_iff
#print axioms IU1638.U_bits_eq
#print axioms IU1638.reads_iff_Wwitness
#print axioms IU1638.budget_iff_WBudget
#print axioms IU1638.tuple_typed_total
#print axioms IU1638.U_eq_WU
#print axioms IU1638.U_bits_eq_WU
