import WGroup1796

/-! Tests on raw names. The input map may be a new graph and its values
can be elements of the group on just the condition under examination. -/
noncomputable section
namespace FixedCardinal.SectionHost
open Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u

structure WTests extends WGroup.{u} where
  U : Label.{u} → W.{u}
  identity : ∀ i, mem unit (U i) = ⊤
  refine : ∀ i, ∃ j, ∀ x y, mem x (U j) ⊓ mem y (U j) ≤ mem (prod (inv x) y) (U i)
  dense : ∀ i, ∃ d : Label.{u} → W.{u}, (∀ a, mem (d a) carrier = ⊤) ∧
    ∀ x, mem x carrier ≤ ⨆ a, mem (prod (inv (d a)) x) (U i)
  kind : (∃ s : ℕ → Label.{u}, ∀ x, mem x carrier ⊓ (⨅ n, mem x (U (s n))) ≤ beq x unit) ∨
    (∀ i g x, mem g carrier ⊓ mem x (U i) ≤ mem (prod (prod g x) (inv g)) (U i))

namespace WTests
open WGroup
variable (G : WTests.{u})

lemma shift {a b x : W.{u}} (h : ⊤ ≤ beq a b) : mem a x ≤ mem b x :=
  (le_inf (le_top.trans h) le_rfl).trans (mem_congr_item _ _ _)

def down : Host C.{u} K where
  H := G.Section
  U := fun i a => mem (G.val a) (G.U i)
  refine := by
    intro i
    obtain ⟨j,h⟩ := G.refine i
    exact ⟨j,fun a b => (h _ _).trans (shift (sym (G.map_val (G.inv_val a)
      (refl (G.val b)))))⟩
  dense := by
    intro i
    obtain ⟨d,hd,h⟩ := G.dense i
    let f (a : Label.{u}) : G.Section := G.pack ⟨d a,hd a⟩
    have key (a : Label.{u}) : ⊤ ≤ beq (G.val (f a)) (d a) :=
      G.repr_eq ⟨d a,hd a⟩
    refine ⟨f,fun x => top_unique (((G.full x).ge.trans (h _)).trans (iSup_mono fun a => ?_))⟩
    exact shift (sym (G.map_val (trans (G.inv_val (f a)) ((key a).trans (G.icong _ _)))
      (refl (G.val x))))
  kind := by
    rcases G.kind with ⟨s,h⟩ | h
    · refine Or.inl ⟨s,fun x hx => G.ext x 1 ?_⟩
      exact trans ((le_inf (G.full x).ge (le_iInf fun n => (hx n).ge)).trans
        (h (G.val x))) (sym G.one_val)
    · exact Or.inr fun i g x => ((le_inf (le_top.trans (G.full g).ge) le_rfl).trans
        (h i _ _)).trans (shift (sym (G.map_val (G.mul_val g x) (G.inv_val g))))

def word (F : W.{u}) (w : List Label.{u}) : W.{u} :=
  w.foldr (fun a b => G.prod (Raw.read F a) b) G.unit

def inputs (F : W.{u}) : C.{u} :=
  Raw.reads Label.{u} F ⊓ ⨅ a : Label.{u}, mem (Raw.read F a) G.carrier

theorem word_value (F : W.{u}) (f : Label.{u} → G.Section)
    (h : ∀ a, G.inputs F ≤ beq (Raw.read F a) (G.val (f a))) (w : List Label.{u}) :
    G.inputs F ≤ beq (G.word F w) (G.val (w.map f).prod) := by
  induction w with
  | nil => exact le_top.trans (sym G.one_val)
  | cons a l ih =>
    rw [List.map_cons,List.prod_cons]
    exact (le_inf ((le_inf (h a) ih).trans (G.cong _ _ _ _))
      (le_top.trans (sym (G.mul_val (f a) (l.map f).prod)))).trans (beq_trans _ _ _)

def fit (V : Field.{u}) (F : W.{u}) : C.{u} :=
  G.inputs F ⊓ ((⨅ i, ⨆ r, ⨅ w, V.cut r w ⇨ mem (G.word F w) (G.U i)) ⊓
    (⨅ r, ⨆ i, ⨅ w, mem (G.word F w) (G.U i) ⇨ V.cut r w))

def admits (V : Field.{u}) : C.{u} := ⨆ F, G.fit V F

theorem descent (V : Field.{u}) : G.admits V ≤ receivesValue V G.down := by
  refine iSup_le fun F => ?_
  choose f hf using fun a : Label.{u} => G.extend (Raw.read F a)
  have he := G.word_value F f (fun a => inf_le_right.trans ((iInf_le _ a).trans (hf a)))
  refine le_iSup_of_le f (le_inf (le_iInf fun i => ?_) (le_iInf fun r => ?_))
  · apply (inf_le_inf_left _ (inf_le_left.trans (iInf_le _ i))).trans
    rw [inf_iSup_eq]
    refine iSup_mono fun r => le_iInf fun w => le_himp_iff.mpr ?_
    exact (le_inf (inf_le_left.trans (inf_le_left.trans (he w)))
      (inf_le_inf_right _ (inf_le_right.trans (iInf_le _ w)) |>.trans
        (le_himp_iff.mp le_rfl))).trans (mem_congr_item _ _ _)
  · apply (inf_le_inf_left _ (inf_le_right.trans (iInf_le _ r))).trans
    rw [inf_iSup_eq]
    refine iSup_mono fun i => le_iInf fun w => le_himp_iff.mpr ?_
    have tr := (le_inf (inf_le_left.trans ((he w).trans_eq (beq_symm _ _))) inf_le_right).trans
      (mem_congr_item _ _ (G.U i))
    refine (le_inf (inf_le_left.trans (inf_le_right.trans (iInf_le _ w))) ?_).trans
      (le_himp_iff.mp le_rfl)
    exact (inf_le_inf_right _ inf_le_left).trans tr

end WTests

theorem omitted_names (h : GCH.{u}) {J : Type u} (hj : #J < 2 ^ K) (G : J → WTests.{u}) :
    (∀ q : ℕ, q.Prime → ∃ V : Field.{u}, Listed V ∧ Primes q V ∧
      (⨆ j, (G j).admits V) = ⊥) ∧
    (∀ p : ℝ, 2 < p → ∃ V : Field.{u}, Listed V ∧ RealSpaces p V ∧
      (⨆ j, (G j).admits V) = ⊥) := by
  obtain ⟨pr,re⟩ := omitted h hj (fun j => (G j).down)
  constructor
  · intro q hq
    obtain ⟨V,dv,hv,e⟩ := pr q hq
    exact ⟨V,dv,hv,bot_unique (iSup_le fun j => ((G j).descent V).trans_eq (e j))⟩
  · intro p hp
    obtain ⟨V,dv,hv,e⟩ := re p hp
    exact ⟨V,dv,hv,bot_unique (iSup_le fun j => ((G j).descent V).trans_eq (e j))⟩

end FixedCardinal.SectionHost
