import IU11121RowsMinor
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem tariff_add (al : FieldE V i b) (hf : ChargeE V b f) (hg : ChargeE V b g)
    (ma : V.mem a b) (md : V.mem d b) (dis : Disjoint V.toSets a d)
    (un : UnionOf V.toSets a d t) (mu : V.mem u b) :
    tariff V f g a u + tariff V f g d u = tariff V f g t u := by
  unfold tariff
  rw [add_add_add_comm]
  congr 1
  · apply hf.2 _ _ _ (inM al ma mu) (inM al md mu)
    · exact fun z l r => dis z ((onM _ _ _ _).mp l).1 ((onM _ _ _ _).mp r).1
    intro z
    simp only [onM,un z]
    tauto
  apply hg.2 _ _ _ (inO al ma mu) (inO al md mu)
  · exact fun z l r => dis z ((onO _ _ _ _).mp l).1 ((onO _ _ _ _).mp r).1
  intro z
  simp only [onO,un z]
  tauto

theorem tariff_local (eq : ∀ x, V.mem x a → (V.mem x u ↔ V.mem x v)) :
    tariff V f g a u = tariff V f g a v := by
  have em : meetE V a u = meetE V a v := V.laws.ext _ _ fun x =>
    (onM _ _ _ x).trans ((and_congr_right (eq x)).trans (onM _ _ _ x).symm)
  have eo : omitE V a u = omitE V a v := V.laws.ext _ _ fun x =>
    (onO _ _ _ x).trans ((and_congr_right fun m => not_congr (eq x m)).trans (onO _ _ _ x).symm)
  unfold tariff
  rw [em,eo]

theorem minor_charge (al : FieldE V i b) (hf : ChargeE V b f) (hg : ChargeE V b g)
    (mh : MinorE V b f g h) : ChargeE V b h := by
  refine ⟨mh.1,?_⟩
  intro a d t ma md dis un
  have mt := al.2.2.2 _ _ _ ma md un
  apply le_antisymm
  · apply (mh.2 t mt).2
    rintro _ ⟨u,mu,rfl⟩
    rw [← tariff_add al hf hg ma md dis un mu]
    exact add_le_add ((mh.2 a ma).1 _ mu) ((mh.2 d md).1 _ mu)
  apply amount_inf_add (mh.2 d md).2
  rintro _ ⟨v,mv,rfl⟩
  rw [add_comm]
  apply amount_inf_add (mh.2 a ma).2
  rintro _ ⟨u,mu,rfl⟩
  rw [add_comm]
  let r := joinE V (meetE V a u) (meetE V d v)
  have mr : V.mem r b := inJ al (inM al ma mu) (inM al md mv)
  have e1 : tariff V f g a r = tariff V f g a u := by
    apply tariff_local
    intro x xa
    have no := dis x xa
    simp only [r,onJ,onM,xa,no,true_and,false_and,or_false]
  have e2 : tariff V f g d r = tariff V f g d v := by
    apply tariff_local
    intro x xd
    have no : ¬ V.mem x a := fun l => dis x l xd
    simp only [r,onJ,onM,xd,no,true_and,false_and,false_or]
  have e := (mh.2 _ mt).1 _ mr
  rw [← tariff_add al hf hg ma md dis un mr,e1,e2] at e
  exact e

theorem minor_monotone (al : FieldE V i b) (hf : ChargeE V b f) (hg : ChargeE V b g)
    (mh : MinorE V b f g h) (ma : V.mem a b) :
    qty V h a ≤ qty V f a ∧ qty V h a ≤ qty V g a := by
  have left := (mh.2 _ ma).1 _ ma
  have right := (mh.2 _ ma).1 _ (inE al)
  have aa : meetE V a a = a := V.laws.ext _ _ fun z => (onM _ _ _ _).trans (iff_of_eq (and_self _))
  have az : omitE V a a = V.empty := V.laws.ext _ _ fun z =>
    (onO _ _ _ _).trans (iff_of_false (fun m => m.2 m.1) (V.laws.empty_spec z))
  have ze : meetE V a V.empty = V.empty := V.laws.ext _ _ fun z =>
    (onM _ _ _ _).trans (iff_of_false (fun m => V.laws.empty_spec z m.2) (V.laws.empty_spec z))
  have za : omitE V a V.empty = a := V.laws.ext _ _ fun z =>
    (onO _ _ _ _).trans (and_iff_left (V.laws.empty_spec z))
  unfold tariff at left right
  rw [aa,az,charge_zero al hg,add_zero] at left
  rw [ze,za,charge_zero al hf,zero_add] at right
  exact ⟨left,right⟩

end
end IU11121.Spectra.FreshRows
