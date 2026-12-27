import WGraph1796

/-! Exact covering numbers with genuine injective group graphs on the word
presentations. The lower bound even excludes non-injective homomorphisms
if they preserve and reflect these neighborhoods. -/
noncomputable section
namespace FixedCardinal.SectionHost
open Cardinal EastonBV EastonBV.Name IU1631 IU1632 Ascent
open InvariantsUniversality.ModelHistory
universe u

def diagonal : W.{u} :=
  .sup Free (fun a => pair (key a) (key a)) (fun _ => ⊤)

variable {V : Field.{u}} {b : C.{u}} {x y z : W.{u}}

theorem diag_test (x y : W.{u}) :
    mem (pair x y) diagonal = ⨆ a : Free.{u}, beq x (key a) ⊓ beq y (key a) := by
  change (⨆ a : Free.{u}, (⊤ : C) ⊓ beq (pair x y) (pair (key a) (key a))) = _
  simp only [top_inf_eq,canonicalPair_beq_eq]

theorem eq_of_edge (h : b ≤ edge (named V) (named V) diagonal x y) : b ≤ beq x y := by
  apply (h.trans inf_le_right).trans
  rw [diag_test]
  exact iSup_le fun _ => comp inf_le_left (Ascent.flip inf_le_right)

theorem edge_of_eq (m : b ≤ mem x (named V).carrier) (e : b ≤ beq x y) :
    b ≤ edge (named V) (named V) diagonal x y := by
  refine le_inf (le_inf m ((le_inf e m).trans (mem_congr_item _ _ _))) ?_
  rw [diag_test]
  apply Ascent.casesOn (A := Free.{u}) m
  exact fun a => le_iSup_of_le a (le_inf inf_le_right
    (comp (inf_le_left.trans (Ascent.flip e)) inf_le_right))

def InjectiveGraph (M N : WTests.{u}) (F : W.{u}) : Prop :=
  ∀ x y z, edge M N F x z ⊓ edge M N F y z ≤ beq x y

theorem id_morph (V : Field.{u}) :
    Morph ⊤ (named V) (named V) diagonal ∧ InjectiveGraph (named V) (named V) diagonal := by
  have e (x y : W.{u}) : edge (named V) (named V) diagonal x y ≤ beq x y :=
    eq_of_edge le_rfl
  refine ⟨⟨fun x => le_iSup_of_le x (edge_of_eq inf_le_right (diag _ _)),
    fun x y z => comp (Ascent.flip (inf_le_left.trans (inf_le_right.trans (e x y))))
      (inf_le_right.trans (e x z)),
    edge_of_eq (named V).one.ge (diag _ _),?_,?_,?_⟩,
    fun x y z => comp (inf_le_left.trans (e x z)) (Ascent.flip (inf_le_right.trans (e y z)))⟩
  · intro x y v w
    rw [top_inf_eq]
    exact edge_of_eq ((inf_le_inf (inf_le_left.trans inf_le_left)
      (inf_le_left.trans inf_le_left)).trans ((named V).closed x v))
      ((inf_le_inf (e x y) (e v w)).trans ((named V).cong x y v w))
  · intro i
    refine le_iSup_of_le i (le_iInf fun x => le_iInf fun y => le_himp_iff.mpr ?_)
    rw [top_inf_eq]
    exact (inf_le_inf_right _ (e x y)).trans (mem_congr_item _ _ _)
  · intro i
    refine le_iSup_of_le i (le_iInf fun x => le_iInf fun y => le_himp_iff.mpr ?_)
    rw [top_inf_eq]
    exact (inf_le_inf_right _ (Ascent.flip (e x y))).trans (mem_congr_item _ _ _)

abbrev AllCuts := Label.{u} → Free.{u} → C.{u}

theorem cuts_card (h : GCH.{u}) : #AllCuts.{u} ≤ 2 ^ K.{u} := by
  have hk := fixedK_uncountable.{u}.le
  have hf : #Free.{u} ≤ K.{u} := free_le.trans_eq (mk_ord_toType _)
  rw [AllCuts,mk_arrow,mk_arrow,lift_id,lift_id,lift_id,lift_id,Label,Color,mk_ord_toType,
    (fixed_cohen h).size, ← power_mul]
  have hm := (mul_le_mul' hf le_rfl).trans_eq (Cardinal.mul_eq_self hk)
  exact ((power_le_power_right (cantor fixedK).le).trans_eq
    power_mul.symm).trans (power_le_power_left (by norm_num)
      ((mul_le_mul' le_rfl hm).trans_eq (Cardinal.mul_eq_self hk)))

theorem tests_ext {M N : WTests.{u}} (h : M.toWGroup = N.toWGroup)
    (g : M.U = N.U) : M = N := by
  cases M
  cases N
  congr

def GraphReceives (U V : Field.{u}) : Prop :=
  ∃ F, Morph ⊤ (named V) (named U) F ∧ InjectiveGraph (named V) (named U) F

theorem graph_number (h : GCH.{u}) {P : Field.{u} → Prop} (hn : WNumber P) :
    Exact P GraphReceives (2 ^ K) := by
  refine exact_of_upper_lower ?_ ?_
  · let S := {a : AllCuts.{u} | ∃ V, P V ∧ near V = a}
    choose H good eq using fun a : S => a.property
    refine ⟨S,H,(mk_subtype_le _).trans (cuts_card h),good,fun V hv => ?_⟩
    let a : S := ⟨near V,V,hv,rfl⟩
    have ht : named (H a) = named V := tests_ext rfl
      (funext fun i => congrArg bank (congrFun (eq a) i))
    refine ⟨a,diagonal,?_⟩
    rw [ht]
    exact id_morph V
  · intro J H cov
    by_contra! hs
    obtain ⟨V,hv,c,miss⟩ := graph_miss hn hs (fun j => named (H j))
    obtain ⟨j,F,m,_⟩ := cov.2 V hv
    exact top_ne_bot (miss _ _ c j _ F m)

theorem five_graphs (h : GCH.{u}) :
    Exact (GroupField (allMetricClass K.{u})) GraphReceives (2 ^ K) ∧
    Exact (GroupField (metricAbelianClass K.{u})) GraphReceives (2 ^ K) ∧
    Exact (GroupField (abelianClass K.{u})) GraphReceives (2 ^ K) ∧
    (∀ T : Set GroupIdentity, NontrivialVariety.{u} T →
      Exact (GroupField (metricClass K.{u} T)) GraphReceives (2 ^ K)) ∧
    ∀ p : ℝ, 2 < p → Exact (BanachField.{u} p) GraphReceives (2 ^ K) := by
  obtain ⟨a,b,c,d,e⟩ := five_numbers h
  exact ⟨graph_number h a,graph_number h b,graph_number h c,fun t ht => graph_number h (d t ht),
    fun p hp => graph_number h (e p hp)⟩

end FixedCardinal.SectionHost
