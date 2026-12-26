import DecoderAPI1645

/-! The two-colour test in the extension. Both colours are checked,
but the test value, the target and all the labels can be new names.
Every identity below holds on the original condition. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Cardinal IU1631 IU1632
universe u

namespace Test
variable {B I X : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}}
open scoped Classical

def atom (i : X) : Index B X where
  piece j := if j = i then ⊤ else ⊥
  total := top_unique (le_iSup_of_le i (by simp))
  apart := by
    intro j k h
    by_cases e : j = i
    · subst j
      simp [h.symm]
    · simp [e]

theorem atom_at (x : Index B X) (i : X) : x.agree (atom i) = x.piece i := by
  apply le_antisymm
  · refine iSup_le fun j => ?_
    by_cases e : j = i
    · subst j
      exact inf_le_left
    · simp [atom, e]
  · exact le_iSup_of_le i (by simp [atom])

theorem trans {x y z : Index B X} {p : B} (h : p ≤ x.agree y) (g : p ≤ y.agree z) :
    p ≤ x.agree z :=
  (le_inf h g).trans (x.agree_trans _ _)

theorem congr_le {p : B} {x y z w : Index B X}
    (h : p ≤ x.agree z) (g : p ≤ y.agree w) : p ⊓ x.agree y ≤ z.agree w :=
  trans (inf_le_left.trans (h.trans_eq (x.agree_symm z)))
    (trans inf_le_right (inf_le_left.trans g))

theorem congr {p : B} {x y z w : Index B X}
    (h : p ≤ x.agree z) (g : p ≤ y.agree w) :
    p ⊓ x.agree y = p ⊓ z.agree w :=
  le_antisymm (le_inf inf_le_left (congr_le h g)) (le_inf inf_le_left
    (congr_le (h.trans_eq (x.agree_symm z)) (g.trans_eq (y.agree_symm w))))

def project (f : X → X) (x : Index B X) : Index B X :=
  x.mix (fun i => atom (f i))

theorem project_congr (f : X → X) (x y : Index B X) :
    x.agree y ≤ (project f x).agree (project f y) := by
  refine iSup_le fun i => ?_
  exact trans (inf_le_left.trans (x.mix_at (fun j => atom (f j)) i))
    (inf_le_right.trans ((y.mix_at (fun j => atom (f j)) i).trans_eq
      (Index.agree_symm _ _)))

variable (e : X × X ≃ X)

def pack (x y : Index B X) : Index B X :=
  x.mix (fun i => y.mix (fun j => atom (e (i,j))))

theorem pack_at (x y : Index B X) (i j : X) :
    x.piece i ⊓ y.piece j ≤ (pack e x y).piece (e (i,j)) := by
  rw [← atom_at (pack e x y)]
  exact trans (inf_le_left.trans
    (x.mix_at (fun k => y.mix (fun l => atom (e (k,l)))) i))
    (inf_le_right.trans (y.mix_at (fun l => atom (e (i,l))) j))

theorem unpack (x y : Index B X) (f : X × X → X) (z : Index B X)
    (h : ∀ i j, x.piece i ⊓ y.piece j ≤ z.piece (f (i,j))) (p : B) :
    p ≤ (project (f ∘ e.symm) (pack e x y)).agree z := by
  have all : (⨆ i, ⨆ j, x.piece i ⊓ y.piece j) = ⊤ := by
    simp only [← inf_iSup_eq, y.total, inf_top_eq, x.total]
  refine le_top.trans (all.ge.trans (iSup_le fun i => iSup_le fun j => ?_))
  have h₁ := (pack_at e x y i j).trans
    ((pack e x y).mix_at (fun k => atom (f (e.symm k))) (e (i,j)))
  rw [e.symm_apply_apply] at h₁
  exact trans h₁ ((h i j).trans_eq ((atom_at z (f (i,j))).symm.trans (Index.agree_symm _ _)))

def receiver (k : I) (d : Color κ × Color κ ≃ Color κ) (H : WeakHost B I κ) :
    BitHost B I κ where
  run x := (H.run (fun i => project (Prod.fst ∘ d.symm) (x i))).agree
    (project (Prod.snd ∘ d.symm) (x k))
  congr p x y h :=
    congr (H.congr p _ _ (fun i => (h i).trans (project_congr _ (x i) (y i))))
      ((h k).trans (project_congr _ (x k) (y k)))

def switch (b : B) : Index B (ULift.{u} Bool) where
  piece i := if i.down then b else bᶜ
  total := by
    apply top_unique
    rw [← sup_compl_eq_top (x := b)]
    exact sup_le (le_iSup_of_le ⟨true⟩ le_rfl) (le_iSup_of_le ⟨false⟩ le_rfl)
  apart := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ h
    · exact (h rfl).elim
    · exact disjoint_compl_left
    · exact disjoint_compl_right
    · exact (h rfl).elim

def ask (c d : X) (b : B) : Index B X :=
  (switch b).mix (fun i => atom (if i.down then c else d))

theorem ask_at {c d : X} (ne : c ≠ d) (b : B) : (ask c d b).agree (atom c) = b := by
  rw [atom_at]
  change (⨆ i : ULift.{u} Bool, (switch b).piece i ⊓ (atom (B := B)
    (if i.down then c else d)).piece c) = b
  refine le_antisymm (iSup_le ?_) (le_iSup_of_le ⟨true⟩ (by simp [switch, atom]))
  rintro ⟨_ | _⟩ <;> simp [switch, atom, ne]

end Test

theorem testCoding {B I : Type u} [CompleteBooleanAlgebra B] [Nonempty I]
    {a κ : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hk : ℵ₀ ≤ κ) :
    (weak B I a κ).Coding (bits B I a κ) := by
  classical
  have card : #(Color κ × Color κ) = #(Color κ) := by
    rw [mk_prod, lift_id, mk_ord_toType, mul_eq_self hk]
  obtain ⟨d⟩ := Cardinal.eq.mp card
  let k := Classical.arbitrary I
  let _ : NoMaxOrder (Color a) := Cardinal.noMaxOrder ha
  let c := zeroColor ha
  obtain ⟨c', hc'⟩ := exists_gt c
  intro p
  refine ⟨Test.receiver k d, fun _ _ => trivial, ?_⟩
  intro q hq _ G _
  let A : (I → Color a) → Val B a := fun x => Test.ask c c' (G x)
  refine ⟨q, hq, le_rfl, A, trivial, ?_⟩
  rintro H _ r hr _ ⟨f, e, he, hf⟩
  let t := e (Test.atom c)
  refine ⟨r, hr, le_rfl, fun i x => Test.pack d (f i x) t, ?_⟩
  intro x
  have hh := H.congr r _ (fun i => f i (x i))
    (fun i => Test.unpack d (f i (x i)) t Prod.fst _ (fun _ _ => inf_le_left) r)
  have ht := Test.unpack d (f k (x k)) t Prod.snd t (fun _ _ => inf_le_right) r
  exact (Test.congr (Test.trans hh (hf x)) ht).trans
    ((he (A x) (Test.atom c)).trans (congrArg (r ⊓ ·) (Test.ask_at hc'.ne (G x))))

end IU1645
end

#print axioms IU1645.Test.unpack
#print axioms IU1645.Test.ask_at
#print axioms IU1645.testCoding
