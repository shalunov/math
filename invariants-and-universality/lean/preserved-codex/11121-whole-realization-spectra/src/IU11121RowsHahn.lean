import IU11121RowsTraceReading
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


/-- Internal Hahn decomposition of the difference of two bounded charges. -/
theorem split_charges (pr : Probability V.toSets p e μ) (cf : ChargeE V e f)
    (cg : ChargeE V e g) (df : TwiceBound V e f μ) (dg : TwiceBound V e g μ) :
    ∃ u, V.mem u e ∧
      (∀ t, V.mem t e → V.sub t u → qty V g t ≤ qty V f t) ∧
      ∀ t, V.mem t e → Disjoint V.toSets t u → qty V f t ≤ qty V g t := by
  have al := sigma_field pr.1
  obtain ⟨h,m⟩ := minor_map al cf cg
  have ch := minor_charge al cf cg m
  obtain ⟨r,cr,hr⟩ := charge_minus al ch cf fun _ ma => (minor_monotone al cf cg m ma).1
  obtain ⟨s,cs,hs⟩ := charge_minus al ch cg fun _ ma => (minor_monotone al cf cg m ma).2
  have small : SmallBoth V p e r s := by
    intro z pos
    by_contra bad
    suffices qty V h p + z ≤ qty V h p + 0 from pos.not_ge (le_of_add_le_add_left this)
    rw [add_zero]
    apply (m.2 p pr.1.2.1).2
    rintro _ ⟨u,mu,rfl⟩
    have eq : meetE V p u = u := V.laws.ext _ _ fun x =>
      (onM _ _ _ _).trans (and_iff_right_of_imp (event_subset pr.1 mu x))
    have cut := charge_split al ch pr.1.2.1 mu
    rw [eq] at cut
    unfold tariff
    rw [eq,← hr _ mu,← hs _ (inO al pr.1.2.1 mu),add_add_add_comm,cut]
    apply add_le_add_right
    exact le_of_not_gt fun l => bad ⟨_,mu,
      (le_add_of_nonneg_right (amount_nonneg _)).trans_lt l,
      (le_add_of_nonneg_left (amount_nonneg _)).trans_lt l⟩
  obtain ⟨u,mu,zr,zs⟩ := separate_charges pr cr cs
    (fun a ma => (le_add_of_nonneg_left (amount_nonneg _)).trans
      ((hr a ma).le.trans (df a ma)))
    (fun a ma => (le_add_of_nonneg_left (amount_nonneg _)).trans
      ((hs a ma).le.trans (dg a ma))) small
  refine ⟨u,mu,?_,?_⟩
  · intro t mt sub
    rw [← hr t mt,← hs t mt]
    exact add_le_add le_rfl ((charge_le al cs mu mt sub).trans (zs.le.trans (amount_nonneg _)))
  intro t mt dis
  rw [← hr t mt,← hs t mt]
  exact add_le_add le_rfl ((charge_le al cr (inO al pr.1.2.1 mu) mt fun _ m =>
    (onO _ _ _ _).mpr ⟨event_subset pr.1 mt _ m,dis _ m⟩).trans (zr.le.trans (amount_nonneg _)))

end
end IU11121.Spectra.FreshRows
