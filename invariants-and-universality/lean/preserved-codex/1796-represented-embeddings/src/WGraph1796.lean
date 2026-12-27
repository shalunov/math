import WExact1796

/-! Genuine graphs of homomorphisms between the named group presentations.
Tests of continuity and reflection quantify over all pairs in the graph,
including pairs whose membership is supported only on a proper condition. -/
noncomputable section
namespace FixedCardinal.SectionHost
open EastonBV EastonBV.Name IU1631 IU1632 Ascent
universe u

variable {M N : WTests.{u}} {F : W.{u}} {b : C.{u}}

def edge (M N : WTests.{u}) (F x y : W.{u}) : C.{u} :=
  mem x M.carrier ⊓ mem y N.carrier ⊓ mem (pair x y) F

structure Morph (b : C.{u}) (M N : WTests.{u}) (F : W.{u}) : Prop where
  total : ∀ x, b ⊓ mem x M.carrier ≤ ⨆ y, edge M N F x y
  unique : ∀ x y z, b ⊓ edge M N F x y ⊓ edge M N F x z ≤ beq y z
  unit : b ≤ edge M N F M.unit N.unit
  prod : ∀ x y v w, b ⊓ edge M N F x y ⊓ edge M N F v w ≤
    edge M N F (M.prod x v) (N.prod y w)
  continuous : ∀ i, b ≤ ⨆ j, ⨅ x, ⨅ y, (edge M N F x y ⊓ mem x (M.U j)) ⇨ mem y (N.U i)
  reflects : ∀ i, b ≤ ⨆ j, ⨅ x, ⨅ y, (edge M N F x y ⊓ mem y (N.U j)) ⇨ mem x (M.U i)

theorem move_edge (M N : WTests.{u}) (F x y z : W.{u}) :
    beq y z ⊓ edge M N F x y ≤ edge M N F x z := by
  exact le_inf (le_inf (inf_le_right.trans (inf_le_left.trans inf_le_left))
    ((inf_le_inf_left _ (inf_le_left.trans inf_le_right)).trans (mem_congr_item _ _ _)))
    ((inf_le_inf (pair_congr (diag _ x) le_rfl) inf_le_right).trans (mem_congr_item _ _ _))

theorem Morph.image (h : Morph b M N F) (x : W.{u}) (hx : b ≤ mem x M.carrier) :
    ∃ y, b ≤ edge M N F x y := by
  obtain ⟨y,hy⟩ := Raw.maximum (edge M N F x) (move_edge M N F x)
  exact ⟨y,((le_inf le_rfl hx).trans (h.total x)).trans_eq hy.symm⟩

theorem word_mem (M : WTests.{u}) (D : W.{u}) (hd : ⊤ ≤ M.inputs D)
    (l : List Label.{u}) : ⊤ ≤ mem (M.word D l) M.carrier := by
  induction l with
  | nil => exact M.one.ge
  | cons a _ ih =>
    exact (le_inf ((hd.trans inf_le_right).trans (iInf_le _ a)) ih).trans
      (M.closed _ _)

def Chart (M : WTests.{u}) (V : Field.{u}) (D : W.{u}) : Prop :=
  ⊤ ≤ M.inputs D ∧
  (∀ i l, V.cut (eps (levels i)) l ≤ mem (M.word D l) (M.U i)) ∧
  ∀ i : Label.{u}, ∃ j, ∀ l, mem (M.word D l) (M.U j) ≤ V.cut (eps (levels i)) l

theorem named_chart (V : Field.{u}) : Chart (named V) V generatorGraph :=
  ⟨le_inf (Raw.family_graph (fun i : Label.{u} => key (atom i))).1.ge
    (le_iInf fun i => inSpace (graph_read (fun i : Label.{u} => key (atom i)) i).ge),
    fun i l => (named_word V i l).ge,fun i => ⟨i,fun l => (named_word V i l).le⟩⟩

theorem Morph.traces {V : Field.{u}} {D : W.{u}} (h : Morph b M N F)
    (hc : Chart M V D) : b ≤ N.admits V := by
  choose f hf using fun a : Label.{u} => h.image (Raw.read D a)
    (le_top.trans ((hc.1.trans inf_le_right).trans (iInf_le _ a)))
  let T := graph f
  have gen (a : Label.{u}) : b ≤ edge M N F (Raw.read D a) (Raw.read T a) :=
    (le_inf (le_top.trans (WGroup.sym (graph_read f a).ge)) (hf a)).trans
      (move_edge M N F _ _ _)
  have words (l : List Label.{u}) : b ≤ edge M N F (M.word D l) (N.word T l) := by
    induction l with
    | nil => exact h.unit
    | cons a _ ih => exact (le_inf (le_inf le_rfl (gen a)) ih).trans (h.prod _ _ _ _)
  refine le_iSup_of_le T (le_inf (le_inf (le_top.trans (Raw.family_graph f).1.ge)
    (le_iInf fun a => (gen a).trans (inf_le_left.trans inf_le_right))) ?_)
  refine le_inf (le_iInf fun i => ?_) (le_iInf fun r => ?_)
  · apply (le_inf le_rfl (h.continuous i)).trans
    rw [inf_iSup_eq]
    refine iSup_le fun j => le_iSup_of_le (eps (levels j)) (le_iInf fun l => ?_)
    apply le_himp_iff.mpr
    have step := le_himp_iff.mp
      (show (⨅ x, ⨅ y, (edge M N F x y ⊓ mem x (M.U j)) ⇨ mem y (N.U i)) ≤
        (edge M N F (M.word D l) (N.word T l) ⊓ mem (M.word D l) (M.U j)) ⇨
          mem (N.word T l) (N.U i) from (iInf_le _ _).trans (iInf_le _ _))
    exact (le_inf (inf_le_left.trans inf_le_right)
      (le_inf (inf_le_left.trans (inf_le_left.trans (words l))) (inf_le_right.trans (hc.2.1 j l)))).trans step
  · obtain ⟨n,hn⟩ := exists_nat_one_div_lt r.property
    obtain ⟨a,ha⟩ := levels_onto.{u} n
    obtain ⟨i,hi⟩ := hc.2.2 a
    apply (le_inf le_rfl (h.reflects i)).trans
    rw [inf_iSup_eq]
    refine iSup_mono fun j => le_iInf fun l => le_himp_iff.mpr ?_
    have step := le_himp_iff.mp
      (show (⨅ x, ⨅ y, (edge M N F x y ⊓ mem y (N.U j)) ⇨ mem x (M.U i)) ≤
        (edge M N F (M.word D l) (N.word T l) ⊓ mem (N.word T l) (N.U j)) ⇨
          mem (M.word D l) (M.U i) from (iInf_le _ _).trans (iInf_le _ _))
    apply (le_inf (inf_le_left.trans inf_le_right)
      (le_inf (inf_le_left.trans (inf_le_left.trans (words l))) inf_le_right)).trans
    apply (step.trans (hi l)).trans
    rw [ha]
    exact truth_mono fun _ hz => hz.trans hn

/-- No nonzero condition supports such a homomorphism, even from another
realization with the same word tests. -/
theorem graph_miss {P : Field.{u} → Prop} (hn : WNumber P)
    {J : Type u} (hj : Cardinal.mk J < 2 ^ K) (G : J → WTests.{u}) :
    ∃ V, P V ∧ Chart (named V) V generatorGraph ∧
      ∀ (M' : WTests.{u}) (D : W.{u}), Chart M' V D → ∀ j b F,
        Morph b M' (G j) F → b = ⊥ := by
  obtain ⟨V,hv,e⟩ := hn.2 J hj G
  exact ⟨V,hv,named_chart _,fun _ _ c j _ _ m =>
    bot_unique ((m.traces c).trans_eq (iSup_eq_bot.mp e j))⟩

end FixedCardinal.SectionHost
