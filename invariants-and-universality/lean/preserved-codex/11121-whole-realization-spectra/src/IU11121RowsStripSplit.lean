import IU11121RowsStripMax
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


def SameBase (V : ZFCModel.{0}) (e ρ ν : V.obj) :=
  ∀ u, V.mem u e → qty V ρ u = qty V ν u

theorem common_base (law : Law V i b μ p d ρ) (pr : Probability V.toSets p d ν)
    (mar : FirstMarginal V.toSets b i μ ν) (be : BaseField V b i e)
    (ed : V.sub e d) : SameBase V e ρ ν := by
  intro u mu
  obtain ⟨r,mr,h⟩ := (be _).mp mu
  obtain ⟨v,hv,ev⟩ := (plane_sides law).1 _ mr
  obtain ⟨w,hw,ew⟩ := mar _ mr
  have eq : u = v := V.laws.ext _ _ fun x => (h _).trans (hv x).symm
  have eq' : u = w := V.laws.ext _ _ fun x => (h _).trans (hw x).symm
  apply amount_eq
  rw [qty_val (probability_charge law.2.2.1).1 (ed _ mu),
    qty_val (probability_charge pr).1 (ed _ mu),eq]
  rw [ev,← eq,eq',ew]

theorem strip_complement (al : FieldE V p d) (cr : ChargeE V d ρ)
    (mu : V.mem u d) (mx : V.mem x d) :
    qty V ρ (meetE V u x) + qty V ρ (meetE V u (omitE V p x)) = qty V ρ u := by
  rw [show meetE V u (omitE V p x) = omitE V u x from V.laws.ext _ _ fun t => by
    rw [onM,onO,onO]
    exact and_congr_right fun m => and_iff_right (field_sub al mu _ m)]
  exact charge_split al cr mu mx

theorem strip_split_pair (pr : Probability V.toSets p d ρ) (pn : Probability V.toSets p d ν)
    (se : Sigma V.toSets p e) (ed : V.sub e d) (base : SameBase V e ρ ν)
    (ma : V.mem a d) (mx : V.mem x d) :
    ∃ u, V.mem u e ∧ StripLE V e ρ (meetE V u x) ν a ∧
      StripLE V e ρ (omitE V (omitE V p x) u) ν (omitE V p a) := by
  have al := sigma_field pr.1
  have ae' := sigma_field se
  have cr := probability_charge pr
  have cn := probability_charge pn
  obtain ⟨η,pη,ev⟩ := base_probability pr se ed
  obtain ⟨f,cf,rf⟩ := charge_on ae' al ed cn ma
  obtain ⟨g,cg,rg⟩ := charge_on ae' al ed cr mx
  have df : TwiceBound V e f η := by
    intro u mu
    rw [rf _ mu,ev _ mu,base _ mu]
    exact (charge_le al cn (ed _ mu) (inM al (ed _ mu) ma)
      (fun _ m => ((onM _ _ _ _).mp m).1)).trans (le_add_of_nonneg_right (amount_nonneg _))
  have dg : TwiceBound V e g η := by
    intro u mu
    rw [rg _ mu,ev _ mu]
    exact (charge_le al cr (ed _ mu) (inM al (ed _ mu) mx)
      (fun _ m => ((onM _ _ _ _).mp m).1)).trans (le_add_of_nonneg_right (amount_nonneg _))
  obtain ⟨u,mu,left,right⟩ := split_charges pη cf cg df dg
  refine ⟨u,mu,?_,?_⟩
  · intro v mv
    have m := inM ae' mv mu
    have k := left _ m (fun _ h => ((onM _ _ _ _).mp h).2)
    rw [rf _ m,rg _ m] at k
    rw [show meetE V v (meetE V u x) = meetE V (meetE V v u) x from
      V.laws.ext _ _ fun t => by simp only [onM,and_assoc]]
    exact k.trans (charge_le al cn (inM al (ed _ mv) ma) (inM al (ed _ m) ma)
      fun _ h => by simp only [onM] at h ⊢;tauto)
  intro v mv
  have m := inO ae' mv mu
  have k := right _ m (fun _ h => ((onO _ _ _ _).mp h).2)
  rw [rf _ m,rg _ m] at k
  rw [show meetE V v (omitE V (omitE V p x) u) = meetE V (omitE V v u) (omitE V p x) from
    V.laws.ext _ _ fun t => by simp only [onM,onO];tauto]
  refine le_trans ?_ (charge_le al cn (inM al (ed _ mv) (inO al al.2.1 ma))
    (inM al (ed _ m) (inO al al.2.1 ma)) fun _ h => by simp only [onM,onO] at h ⊢;tauto)
  apply le_of_add_le_add_left (a := qty V ν (meetE V (omitE V v u) a))
  rw [strip_complement al cn (ed _ m) ma,← base _ m,← strip_complement al cr (ed _ m) mx]
  exact add_le_add k le_rfl

end
end IU11121.Spectra.FreshRows
