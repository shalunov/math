import RealizeArrow1639

/-! Gluing arbitrary local multiplication tables, even when the domain
depends on the Boolean piece. The filler is the one-element group. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
namespace IU1639.NamedGroup
universe u v w
variable {κ : Cardinal.{u}} {B : Type v} [CompleteBooleanAlgebra B]
  {p a b c d : B}

def Same (p a b : B) : Prop := p ⊓ a = p ⊓ b

theorem Same.self (p a : B) : Same p a a := rfl

theorem Same.inf (ha : Same p a b) (hc : Same p c d) : Same p (a ⊓ c) (b ⊓ d) := by
  unfold Same at *
  rw [← inf_assoc,ha,inf_right_comm,hc,inf_right_comm,inf_assoc]

theorem Same.le (ha : Same p a b) {q : B} (hq : q ≤ p) (h : q ≤ a) : q ≤ b :=
  ((le_inf hq h).trans_eq ha).trans inf_le_right

theorem Same.flip (ha : Same p a b) : Same p b a := Eq.symm ha

theorem Same.imp (ha : Same p a b) (hc : Same p c d) : Same p (a ⇨ c) (b ⇨ d) := by
  have f {a b c d : B} (h : Same p a b) (k : Same p c d) :
      p ⊓ (a ⇨ c) ≤ p ⊓ (b ⇨ d) := by
    refine le_inf inf_le_left (le_himp_iff.mpr ?_)
    have hp : p ⊓ (a ⇨ c) ⊓ b ≤ p := inf_le_left.trans inf_le_left
    exact k.le hp ((le_inf (inf_le_left.trans inf_le_right)
      (h.flip.le hp inf_le_right)).trans (le_himp_iff.mp le_rfl))
  exact le_antisymm (f ha hc) (f ha.flip hc.flip)

theorem Same.all {I : Sort w} {f g : I → B} (h : ∀ i, Same p (f i) (g i)) :
    Same p (⨅ i, f i) (⨅ i, g i) :=
  le_antisymm (le_inf inf_le_left (le_iInf fun i => (h i).le inf_le_left
      (inf_le_right.trans (iInf_le _ i))))
    (le_inf inf_le_left (le_iInf fun i => (h i).flip.le inf_le_left
      (inf_le_right.trans (iInf_le _ i))))

theorem Same.some {I : Sort w} {f g : I → B} (h : ∀ i, Same p (f i) (g i)) :
    Same p (⨆ i, f i) (⨆ i, g i) := by
  unfold Same
  rw [inf_iSup_eq,inf_iSup_eq]
  exact iSup_congr h

def Match (p : B) (A H : Table κ B) : Prop :=
  (∀ x, Same p (A.1 x) (H.1 x)) ∧ ∀ t, Same p (A.2 t) (H.2 t)

variable {A H : Table κ B}
theorem Match.word (h : Match p A H) {n : ℕ} (v : Fin n → Slot κ)
    (w : GroupWord) (z : Slot κ) : Same p (wordTruth A.2 v w z) (wordTruth H.2 v w z) := by
  induction w generalizing z with
  | one => exact h.2 _
  | var => exact Same.self _ _
  | inv w ih => exact Same.some fun i => (ih i).inf (Same.some fun _ => (h.2 _).inf (h.2 _))
  | mul _ _ ih jh => exact Same.some fun i => (ih i).inf (Same.some fun j => (jh j).inf (h.2 _))

theorem Match.group (h : Match p A H) : Same p (groupTest A) (groupTest H) := by
  unfold groupTest
  repeat' first
    | apply Same.self | apply h.1 | apply h.2 | apply Same.inf
    | apply Same.imp | apply (Same.all); intro i
    | apply (Same.some); intro i

theorem Match.model (h : Match p A H) (R : ℕ → B) :
    Same p (modelTest R A) (modelTest R H) :=
  h.group.inf (Same.all fun _ => (Same.self _ _).imp (Same.all fun _ =>
    (Same.all fun _ => h.1 _).imp (Same.some fun z => (h.word _ _ z).inf (h.word _ _ z))))

theorem Match.target (h : Match p A H) (D : Table κ B) (F : Arrow κ B) :
    Same p (arrowTest D A F) (arrowTest D H F) := by
  unfold arrowTest
  repeat' first
    | apply Same.self | apply h.1 | apply h.2 | apply Same.inf
    | apply Same.imp | apply (Same.all); intro i

def splice (p : B) (A H : Table κ B) : Table κ B :=
  (fun x => p ⊓ A.1 x ⊔ pᶜ ⊓ H.1 x, fun t => p ⊓ A.2 t ⊔ pᶜ ⊓ H.2 t)

theorem left_piece (p : B) (A H : Table κ B) : Match p A (splice p A H) := by
  constructor <;> intro <;> simp only [Same,splice,inf_sup_left,← inf_assoc,inf_idem,
    inf_compl_eq_bot,bot_inf_eq,sup_bot_eq]

theorem right_piece (p : B) (A H : Table κ B) : Match pᶜ H (splice p A H) := by
  constructor <;> intro <;> simp only [Same,splice,inf_sup_left,← inf_assoc,inf_idem,
    compl_inf_eq_bot,bot_inf_eq,bot_sup_eq]

theorem trivial_host (hk : ℵ₀ ≤ κ) (R : ℕ → B) : ∃ T : Table κ B, modelTest R T = ⊤ := by
  let s := toOrdinalSlots (a := κ) (X := PUnit.{u+1})
    (mk_punit.trans_le (one_le_aleph0.trans hk))
  let R' : ℕ → Prop := fun _ => True
  have hm := (code_model R' s).mpr (fun _ _ _ => Subsingleton.elim _ _)
  refine ⟨push (bitHom B) (guestCode s),top_unique ?_⟩
  have ht : bitHom B (modelTest R' (guestCode s)) = ⊤ := bit_pos hm
  rw [map_model (bitHom B) R' (guestCode s)] at ht
  refine ht.ge.trans (inf_le_inf le_rfl ?_)
  apply iInf_mono
  intro e
  exact himp_le_himp (le_top.trans (bit_pos (show R' (equationCode e) from trivial)).ge) le_rfl

end IU1639.NamedGroup
