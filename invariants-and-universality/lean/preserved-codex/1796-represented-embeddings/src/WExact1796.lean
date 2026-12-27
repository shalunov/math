import WAscent1796

/-! Realizing the upper list by well-founded names of abelian groups with
Boolean-valued neighborhoods. Only finite words enter the comparison. -/
noncomputable section
namespace FixedCardinal.SectionHost
open Cardinal IU1631 IU1632 EastonBV EastonBV.Name Ascent
open InvariantsUniversality.ModelHistory
universe u

theorem near_one (V : Field.{u}) (i : Label.{u}) : near V i 1 = ⊤ := by
  refine truth_all fun z => ?_
  change ‖ev V z 0‖ < _
  rw [map_zero,norm_zero]
  exact (eps _).property

lemma fromBank {A : Type u} {u : A → C.{u}} {a : A} {x : W.{u}} {b : C.{u}}
    (h : b ≤ beq x (key a)) (ha : b ≤ u a) : b ≤ mem x (bank u) :=
  (le_inf (Ascent.flip h) (ha.trans_eq (get a u).symm)).trans (mem_congr_item _ _ _)

def named (V : Field.{u}) : WTests.{u} where
  toWGroup := liftGroup Free.{u}
  U i := bank (near V i)
  identity i := (get _ _).trans (near_one V i)
  refine := by
    intro i
    obtain ⟨j,h⟩ := near_refine V i
    refine ⟨j,fun x y => ?_⟩
    rw [loc,loc,iSup_inf_eq]
    refine iSup_le fun a => ?_
    rw [inf_iSup_eq]
    refine iSup_le fun b => fromBank (mulAt
      (negAt (inf_le_left.trans (inf_le_right : _ ⊓ beq x (key a) ≤ _)))
      (inf_le_right.trans (inf_le_right : _ ⊓ beq y (key b) ≤ _))) ?_
    exact (inf_le_inf inf_le_left inf_le_left).trans (h a b)
  dense := by
    intro i
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp free_le.{u}
    refine ⟨fun a => key (Function.invFun e a),fun a => key_mem _,fun x => ?_⟩
    apply Ascent.casesOn (A := Free.{u}) (x := x) le_rfl
    intro a
    refine le_iSup_of_le (e a) ?_
    simp only [Function.leftInverse_invFun e.injective a]
    refine fromBank (mulAt (negAt (diag _ (key a))) inf_le_right) ?_
    rw [inv_mul_cancel,near_one]
    exact le_top
  kind := by
    right
    intro i g x
    apply Ascent.casesOn (A := Free.{u}) (x := g) inf_le_left
    intro a
    rw [loc, inf_iSup_eq, iSup_inf_eq]
    refine iSup_le fun b => ?_
    have step {p : C.{u}} (ha : p ≤ beq g (key a)) (hb : p ≤ beq x (key b))
        (hc : p ≤ near V i b) : p ≤ mem (times Free (times Free g x) (minus Free g))
          (bank (near V i)) := by
      apply fromBank (mulAt (mulAt ha hb) (negAt ha))
      rwa [mul_comm a,mul_inv_cancel_right]
    exact step inf_le_right (inf_le_left.trans (inf_le_right.trans inf_le_right))
      (inf_le_left.trans (inf_le_right.trans inf_le_left))

def generatorGraph : W.{u} := graph (fun i : Label.{u} => key (atom i))

theorem read_generator (V : Field.{u}) (w : List Label.{u}) :
    ⊤ ≤ beq ((named V).word generatorGraph w) (key (w.map atom).prod) := by
  induction w with
  | nil => exact diag _ _
  | cons a l ih =>
    rw [List.map_cons,List.prod_cons]
    exact mulAt (graph_read (fun i : Label.{u} => key (atom i)) a).ge ih

theorem named_word (V : Field.{u}) (i : Label.{u}) (w : List Label.{u}) :
    mem ((named V).word generatorGraph w) ((named V).U i) = V.cut (eps (levels i)) w := by
  have he := local_mem (read_generator V w) (near V i)
  rw [top_inf_eq,top_inf_eq] at he
  exact he.trans (reads_word V i w)

theorem named_fit (U V : Field.{u}) (h : profile U = profile V) : (named U).admits V = ⊤ := by
  apply top_unique
  refine le_iSup_of_le generatorGraph (le_inf (le_inf (Raw.family_graph
    (fun i : Label.{u} => key (atom i))).1.ge (le_iInf fun i =>
      inSpace (graph_read (fun i : Label.{u} => key (atom i)) i).ge))
    (le_inf (le_iInf fun i => ?_) (le_iInf fun r => ?_)))
  · refine le_iSup_of_le (eps (levels i)) (le_iInf fun w => le_himp_iff.mpr ?_)
    rw [top_inf_eq,named_word]
    exact (congrFun (congrFun h _) w).ge
  · obtain ⟨n,hn⟩ := exists_nat_one_div_lt r.property
    obtain ⟨i,hi⟩ := levels_onto.{u} n
    refine le_iSup_of_le i (le_iInf fun w => le_himp_iff.mpr ?_)
    rw [top_inf_eq,named_word,hi]
    have e : V.cut (eps n) w ≤ V.cut r w := truth_mono fun _ hz => hz.trans hn
    exact (congrFun (congrFun h n) w).le.trans e

/-- Top coverage uses actual named groups obtained from members of P. A smaller
list of arbitrary named tests has bottom coverage even locally. -/
def WNumber (P : Field.{u} → Prop) : Prop :=
  Exact P (fun U V => (named U).admits V = ⊤) (2 ^ K) ∧
    ∀ (J : Type u), #J < 2 ^ K → ∀ G : J → WTests.{u},
      ∃ V, P V ∧ (⨆ j, (G j).admits V) = ⊥

theorem w_number (h : GCH.{u}) {P : Field.{u} → Prop} (b : Blocks P) : WNumber P := by
  have low (J : Type u) (hj : #J < 2 ^ K) (G : J → WTests.{u}) :
      ∃ V, P V ∧ (⨆ j, (G j).admits V) = ⊥ := by
    obtain ⟨V,hv,e⟩ := b J hj (fun j => (G j).down)
    exact ⟨V,hv,bot_unique (iSup_le fun j => ((G j).descent V).trans_eq (e j))⟩
  refine ⟨exact_of_upper_lower ?_ ?_,low⟩
  · let S := {a : Profile.{u} | ∃ V, P V ∧ profile V = a}
    choose H good eq using fun a : S => a.property
    refine ⟨S,H,(mk_subtype_le _).trans (profile_card h),good,fun V hv => ?_⟩
    let a : S := ⟨profile V,V,hv,rfl⟩
    exact ⟨a,named_fit (H a) V (eq a)⟩
  · intro J H cov
    by_contra! hs
    obtain ⟨V,hv,he⟩ := low J hs (fun j => named (H j))
    obtain ⟨j,hj⟩ := cov.2 V hv
    exact top_ne_bot (hj.symm.trans (iSup_eq_bot.mp he j))

theorem five_numbers (h : GCH.{u}) :
    WNumber (GroupField (allMetricClass K.{u})) ∧
    WNumber (GroupField (metricAbelianClass K.{u})) ∧
    WNumber (GroupField (abelianClass K.{u})) ∧
    (∀ T : Set GroupIdentity, NontrivialVariety.{u} T →
      WNumber (GroupField (metricClass K.{u} T))) ∧
    ∀ p : ℝ, 2 < p → WNumber (BanachField.{u} p) := by
  obtain ⟨a,b,c,d,e⟩ := all_blocks h
  exact ⟨w_number h a,w_number h b,w_number h c,fun t ht => w_number h (d t ht),
    fun p hp => w_number h (e p hp)⟩

end FixedCardinal.SectionHost
