import DecoderAPI1645
import ExactTransfer1631

/-! §16.4.5. Use the actual interpolation of §16.3.1 on the checked
    labels. One ground injection on the palette induces an injection
    throughout the Boolean extension, including on moving colours. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Cardinal IU1631 IU1632 EastonBV EastonBV.Name
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {a κ : Cardinal.{u}}

namespace WeakAscent

def promote (e : Color a ↪ Color κ) (x : Val B a) : Val B κ :=
  x.mix (fun i => pureColor B (e i))

/-- Reindexing a partition along a ground injection preserves the entire
    Boolean truth value of equality. -/
theorem promote_agree (e : Color a ↪ Color κ) (x y : Val B a) :
    (promote e x).agree (promote e y) = x.agree y := by
  have keep (z : Val B a) (i : Color a) : z.piece i ≤ (promote e z).piece (e i) :=
    le_iSup_of_le i (by rw [pureColor_at, inf_top_eq])
  have off (i : Color a) {k : Color κ} (h : e i ≠ k) :
      (pureColor B (e i)).piece k ≤ ⊥ := by
    have h' := ((pureColor B (e i)).apart h).le_bot
    rwa [pureColor_at, top_inf_eq] at h'
  refine le_antisymm (iSup_le fun k => ?_)
    (iSup_le fun i => le_iSup_of_le (e i) (inf_le_inf (keep x i) (keep y i)))
  change (⨆ i, x.piece i ⊓ (pureColor B (e i)).piece k) ⊓
    (⨆ j, y.piece j ⊓ (pureColor B (e j)).piece k) ≤ _
  rw [iSup_inf_eq]
  refine iSup_le fun i => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun j => ?_
  by_cases hi : e i = k
  · by_cases hj : e j = k
    · have h : i = j := e.injective (hi.trans hj.symm)
      subst j
      exact le_iSup_of_le i (inf_le_inf inf_le_left inf_le_left)
    · exact inf_le_right.trans (inf_le_right.trans ((off j hj).trans bot_le))
  · exact inf_le_left.trans (inf_le_right.trans ((off i hi).trans bot_le))

variable (d : Color κ) (f : (I → Color κ) → Val B κ)

/-- The output name is the very same one used by the §16.3.1 decoder. -/
def evaluate (x : I → Val B κ) : Val B κ :=
  colors (κ := κ) ⟨output d f (fun i => denote (x i)), output_mem d f _⟩

theorem evaluate_spec (x : I → Val B κ) :
    beq (output d f (fun i => denote (x i))) (denote (evaluate d f x)) = ⊤ :=
  colors_spec (κ := κ) ⟨_, output_mem d f _⟩

def receiver : WeakHost B I κ where
  run := evaluate d f
  congr p x y h := by
    have hg : p ≤ beq (graph (fun i => denote (x i))) (graph (fun i => denote (y i))) := by
      rw [graph_eq]
      exact le_iInf fun i => (h i).trans_eq (denote_agree _ _).symm
    rw [← denote_agree]
    have hx := (evaluate_spec d f x).ge.trans_eq (beq_symm _ _)
    have hy := (evaluate_spec d f y).ge
    exact (le_inf (le_top.trans hx) ((le_inf (output_congr d f hg) (le_top.trans hy)).trans
      (beq_trans _ _ _))).trans (beq_trans _ _ _)

theorem receiver_ground (b : I → Color κ) :
    (receiver d f).run (fun i => pureColor B (b i)) = f b := by
  let x := fun i => pureColor B (b i)
  let t := fun i => denote (x i)
  have hr : (⊤ : B) ≤ region t b := by
    refine le_iInf fun i => ?_
    change ⊤ ≤ beq (denote (pureColor B (b i))) (check (ordLabel κ.ord (b i)))
    rw [denote_at, pureColor_at]
  have ho := hr.trans ((interpolate_spec d f t).1 b)
  have hx := (evaluate_spec d f x).ge.trans_eq (beq_symm _ _)
  apply (agree_eq_top_iff _ _).mp
  rw [← denote_agree]
  exact top_unique ((le_inf hx ho).trans (beq_trans _ _ _))

end WeakAscent
open WeakAscent

/-- A ground covering family of fixed-palette tables gives a family of
    the same length receiving all weak guests in the extension. -/
theorem weakUpper [Nonempty I] {τ : Ordinal.{u}} (hk : ℵ₀ ≤ κ) (hak : a ≤ κ)
    (count : #(Index B (Color κ)) = κ)
    (ground : tableCover (fun _ : I => Color a) κ τ) (p : B) :
    (weak B I a κ).Cover τ p := by
  obtain ⟨L,hL⟩ := ground
  have hcard : #(Color a) ≤ #(Color κ) := by rwa [mk_ord_toType, mk_ord_toType]
  let e := ((Cardinal.le_def _ _).mp hcard).some
  let c := codes count
  let H (j : τ.ToType) := receiver (zeroColor hk) (fun t => c (L j t))
  refine ⟨H, fun _ => trivial, ?_⟩
  intro q hq _ A _
  let G : (I → Color a) → Color κ := fun x => c.symm (promote e (A x))
  obtain ⟨j,l,hl⟩ := hL G
  refine ⟨q, hq, le_rfl, j, fun i z => pureColor B (l i z), promote e,
    fun x y => congrArg (q ⊓ ·) (promote_agree e x y), ?_⟩
  intro x
  have he : (H j).run (fun i => pureColor B (l i (x i))) = promote e (A x) := by
    exact (receiver_ground (zeroColor hk) (fun t => c (L j t)) (fun i => l i (x i))).trans
      ((congrArg c (hl x).symm).trans (c.apply_symm_apply _))
  exact le_top.trans ((agree_eq_top_iff _ _).mpr he).ge

end IU1645
end

#print axioms IU1645.WeakAscent.promote_agree
#print axioms IU1645.WeakAscent.receiver_ground
#print axioms IU1645.weakUpper
