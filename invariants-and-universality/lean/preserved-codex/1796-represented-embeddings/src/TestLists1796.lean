import DenseFields1796

/-! Upper bound at the level of Boolean neighborhood tests. Use the free
abelian group on a dense enumeration to present the word tests of a field. -/
noncomputable section
namespace FixedCardinal.SectionHost
open Cardinal IU1631
universe u

theorem truth_mono {P Q : Point.{u} → Prop} (h : ∀ z, P z → Q z) :
    truth P ≤ truth Q :=
  iSup_le fun _ => iSup_le fun ha => le_truth fun z hz => h z (ha z hz)

theorem truth_both {P Q R : Point.{u} → Prop} (h : ∀ z, P z → Q z → R z) :
    truth P ⊓ truth Q ≤ truth R := by
  unfold truth
  rw [iSup_inf_eq]
  refine iSup_le fun a => ?_
  rw [iSup_inf_eq]
  refine iSup_le fun ha => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun b => ?_
  rw [inf_iSup_eq]
  exact iSup_le fun hb => le_truth fun z hz => h z (ha z hz.1) (hb z hz.2)

theorem truth_all {P : Point.{u} → Prop} (h : ∀ z, P z) : truth P = ⊤ :=
  top_unique (le_truth fun z _ => h z)

def eps (n : ℕ) : Radius := ⟨1 / (n + 1 : ℝ), by positivity⟩

def levels : Label.{u} → ℕ :=
  Function.invFun (Cardinal.lift_mk_le'.mp (show lift.{u} #ℕ ≤ lift.{0} #Label.{u}
    by rw [mk_nat,lift_aleph0,lift_uzero,Label,Color,mk_ord_toType]
       exact fixedK_uncountable.le)).some

theorem levels_onto : Function.Surjective levels.{u} := by
  unfold levels
  exact Function.invFun_surjective (Function.Embedding.injective _)

abbrev Free := Multiplicative (Label.{u} →₀ ℤ)

theorem free_le : #Free.{u} ≤ #Label.{u} := by
  have hi : Infinite Label.{u} :=
    infinite_iff.mpr (fixedK_uncountable.le.trans_eq (mk_ord_toType _).symm)
  change #(Label.{u} →₀ ℤ) ≤ _
  rw [mk_finsupp_lift_of_infinite,mk_int,lift_aleph0,lift_uzero]
  exact max_le le_rfl (infinite_iff.mp hi)

def ev (V : Field.{u}) (z : Point.{u}) : (Label.{u} →₀ ℤ) →+ V.E z :=
  Finsupp.liftAddHom fun i => zmultiplesHom _ (V.v z i)

def atom (i : Label.{u}) : Free.{u} := Multiplicative.ofAdd (Finsupp.single i 1)

def near (V : Field.{u}) (i : Label.{u}) (a : Free.{u}) : C.{u} :=
  truth fun z => ‖ev V z a.toAdd‖ < (eps (levels i)).val

theorem near_refine (V : Field.{u}) (i : Label.{u}) :
    ∃ j, ∀ a b, near V j a ⊓ near V j b ≤ near V i (a⁻¹ * b) := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (half_pos (eps (levels i)).property)
  obtain ⟨j,hj⟩ := levels_onto.{u} n
  refine ⟨j,fun a b => truth_both fun z ha hb => ?_⟩
  rw [hj] at ha hb
  change ‖ev V z (-a.toAdd + b.toAdd)‖ < _
  rw [map_add,map_neg]
  have e : (eps n).val < (eps (levels i)).val / 2 := hn
  exact (norm_add_le _ _).trans_lt (by rw [norm_neg]
                                       exact (add_lt_add (ha.trans e) (hb.trans e)).trans_eq
                                         (add_halves _))

def presentation (V : Field.{u}) : Host C.{u} K where
  H := Free.{u}
  U := near V
  refine := near_refine V
  dense := by
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp free_le.{u}
    intro i
    refine ⟨Function.invFun e,fun x => top_unique (le_iSup_of_le (e x) ?_)⟩
    rw [Function.leftInverse_invFun e.injective x,inv_mul_cancel]
    exact (truth_all (fun z => by
      change ‖ev V z 0‖ < _
      rw [map_zero,norm_zero]
      exact (eps _).property)).ge
  kind := Or.inr fun i g x => by rw [mul_comm g, mul_inv_cancel_right]

theorem reads_word (V : Field.{u}) (i : Label.{u}) (w : List Label.{u}) :
    (presentation V).test i (w.map atom) = V.cut (eps (levels i)) w := by
  have key (z : Point.{u}) :
      ev V z (w.map atom).prod.toAdd = (w.map (V.v z)).sum := by
    induction w with
    | nil => exact map_zero _
    | cons a t ih =>
      rw [List.map_cons,List.prod_cons,List.map_cons,List.sum_cons]
      change ev V z (Finsupp.single a 1 + (t.map atom).prod.toAdd) = _
      rw [map_add,ih]
      simp only [ev,Finsupp.liftAddHom_apply_single,zmultiplesHom_apply,one_smul]
  change truth (fun z => ‖ev V z (w.map atom).prod.toAdd‖ < _) = _
  simp only [key,Guest.cut]

abbrev Profile := ℕ → List Label.{u} → C.{u}
def profile (V : Field.{u}) : Profile.{u} := fun n => V.cut (eps n)

theorem profile_match (U V : Field.{u}) (h : profile U = profile V) :
    receivesValue V (presentation U) = ⊤ := by
  apply top_unique
  refine le_iSup_of_le atom (le_inf (le_iInf fun i => ?_) (le_iInf fun r => ?_))
  · refine le_iSup_of_le (eps (levels i)) (le_iInf fun w => le_himp_iff.mpr ?_)
    rw [top_inf_eq,reads_word]
    exact (congrFun (congrFun h _) w).ge
  · obtain ⟨n,hn⟩ := exists_nat_one_div_lt r.property
    obtain ⟨i,hi⟩ := levels_onto.{u} n
    refine le_iSup_of_le i (le_iInf fun w => le_himp_iff.mpr ?_)
    rw [top_inf_eq,reads_word,hi]
    have e : V.cut (eps n) w ≤ V.cut r w := truth_mono fun _ hz => hz.trans hn
    exact (congrFun (congrFun h n) w).le.trans e

theorem profile_card (h : GCH.{u}) : #Profile.{u} ≤ 2 ^ K.{u} := by
  have hk := fixedK_uncountable.{u}.le
  have hl : #(List Label.{u}) ≤ K.{u} :=
    (mk_list_le_max _).trans (max_le hk (mk_ord_toType _).le)
  rw [Profile,mk_arrow,mk_arrow,lift_id,lift_id,lift_uzero,mk_nat,lift_aleph0,
    (fixed_cohen h).size, ← power_mul]
  have hm := (mul_le_mul' hl hk).trans_eq (Cardinal.mul_eq_self hk)
  exact ((power_le_power_right (cantor fixedK).le).trans_eq
    power_mul.symm).trans (power_le_power_left (by norm_num)
      ((mul_le_mul' le_rfl hm).trans_eq (Cardinal.mul_eq_self hk)))

end FixedCardinal.SectionHost
