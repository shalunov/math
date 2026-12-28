import IU11121RowsMaxNull
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem below_twice (le : BelowE V d f g) : TwiceBound V d f g :=
  fun _ m => (le _ m).trans (le_add_of_nonneg_right (amount_nonneg _))

theorem charge_under_zero (al : FieldE V i b) (cf : ChargeE V b f) (ma : V.mem a b)
    (md : V.mem d b) (sub : V.sub d a) (zero : qty V f a = 0) : qty V f d = 0 :=
  le_antisymm ((charge_le al cf ma md sub).trans_eq zero) (amount_nonneg _)

theorem overlap_set (pr : Probability V.toSets p e μ) (cf : ChargeE V e f)
    (df : BelowE V e f μ) (pos : qty V f p ≠ 0) :
    ∃ s, V.mem s e ∧ qty V μ s ≠ 0 ∧
      ∀ g, ChargeE V e g → BelowE V e g μ → qty V g s ≠ 0 →
        ∃ h, ChargeE V e h ∧ BelowE V e h f ∧ BelowE V e h g ∧ qty V h p ≠ 0 := by
  have al := sigma_field pr.1
  obtain ⟨u,mu,zu,top⟩ := charge_max_null pr cf (below_twice df)
  let s := omitE V p u
  have ms : V.mem s e := inO al al.2.1 mu
  have ps : qty V μ s ≠ 0 := by
    intro z
    apply pos
    rw [← charge_part al cf al.2.1 mu (field_sub al mu),zu,zero_add]
    exact le_antisymm ((df s ms).trans_eq z) (amount_nonneg _)
  refine ⟨s,ms,ps,?_⟩
  intro g cg dg pg
  obtain ⟨h,mh⟩ := minor_map al cg cf
  have l (a) (ma : V.mem a e) := minor_monotone al cg cf mh ma
  refine ⟨_,minor_charge al cg cf mh,fun _ m => (l _ m).2,fun _ m => (l _ m).1,?_⟩
  intro zero
  obtain ⟨v,mv,zg,zf⟩ := separate_charges pr cg cf (below_twice dg) (below_twice df)
    (minor_zeros pr.1 mh zero)
  have zi := top _ (inM al ms mv) (charge_under_zero al cf mv (inM al ms mv)
    (fun _ m => ((onM _ _ _ _).mp m).2) zf)
    (fun _ m => ((onO _ _ _ _).mp ((onM _ _ _ _).mp m).1).2)
  have gz := le_antisymm ((dg _ (inM al ms mv)).trans_eq zi) (amount_nonneg _)
  apply pg
  rw [← charge_split al cg ms mv,gz,zero_add]
  exact charge_under_zero al cg (inO al al.2.1 mv) (inO al ms mv)
    (fun _ m => (onO _ _ _ _).mpr
      ⟨field_sub al ms _ ((onO _ _ _ _).mp m).1,((onO _ _ _ _).mp m).2⟩) zg

theorem restricted_charge (se : Sigma V.toSets p e) (sd : Sigma V.toSets p d)
    (ed : V.sub e d) (cf : ChargeE V d f) :
    ∃ g, ChargeE V e g ∧ ∀ a, V.mem a e → qty V g a = qty V f a := by
  obtain ⟨g,cg,ev⟩ := charge_on (sigma_field se) (sigma_field sd) ed cf sd.2.1
  refine ⟨_,cg,fun a m => ?_⟩
  have eq : meetE V a p = a := V.laws.ext _ _ fun x =>
    (onM _ _ _ x).trans (and_iff_left_of_imp (event_subset se m x))
  rw [ev _ m,eq]

theorem dominated_continuity (sd : Sigma V.toSets p d) (cf : ChargeE V d f)
    (ct : ContinuousFromBelow V d f) (cg : ChargeE V d g) (le : BelowE V d g f) :
    ContinuousFromBelow V d g := by
  intro s a ms inc un q hit
  have al := sigma_field sd
  have ma := sd.2.2.2 _ _ ms un
  rw [← qty_val cg.1 ma] at hit
  obtain ⟨z,lt,mz⟩ := smaller_amount _ hit
  by_contra bad
  have read (q) (mq : V.mem q (qty V f a).val) :
      ∃ u, (∃ n, V.mem n V.omega ∧ qty V f (V.app s n) = u) ∧ V.mem q u.val := by
    rw [qty_val cf.1 ma] at mq
    obtain ⟨n,mn,h⟩ := ct s a ms inc un q mq
    exact ⟨_,⟨_,mn,rfl⟩,by rw [qty_val cf.1 (ms.2 _ mn).1];exact h⟩
  apply lt.not_ge
  apply le_of_add_le_add_right (a := qty V f a)
  apply add_sup ⟨_,_,V.laws.infinity.1.1,rfl⟩ read
  rintro _ ⟨n,mn,rfl⟩
  have mn' := (ms.2 _ mn).1
  have cap : qty V g (V.app s n) ≤ z := by
    apply le_of_not_ge
    intro l
    exact bad ⟨n,mn,by rw [← qty_val cg.1 mn'];exact l q mz⟩
  have sub : V.sub (V.app s n) a := fun _ m => (un _).mpr ⟨_,mn,m⟩
  rw [← charge_part al cg ma mn' sub,← charge_part al cf ma mn' sub,
    add_assoc,add_comm (qty V g (omitE V a (V.app s n)))]
  exact add_le_add cap (add_le_add_right (le _ (inO al ma mn')) _)

end
end IU11121.Spectra.FreshRows
