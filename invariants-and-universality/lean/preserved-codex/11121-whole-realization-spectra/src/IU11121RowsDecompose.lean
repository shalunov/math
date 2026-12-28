import IU11121RowsMinorAdd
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


def BelowE (V : ZFCModel.{0}) (b f g : V.obj) :=
  ∀ a, V.mem a b → qty V f a ≤ qty V g a

def TotalE (V : ZFCModel.{0}) (b f g h : V.obj) :=
  ∀ a, V.mem a b → qty V f a + qty V g a = qty V h a

theorem charge_minus (al : FieldE V i b) (hf : ChargeE V b f) (hg : ChargeE V b g)
    (le : BelowE V b f g) : ∃ h, ChargeE V b h ∧ TotalE V b f h g := by
  obtain ⟨r,hr⟩ := V.relate b (money V) (push f (V.env g))
    (fun s => ∃ x z, V.atPair (s 2) (s 0) x ∧ V.atPair (s 3) (s 0) z ∧ Add V.toSets x (s 1) z)
    (by repeat' first | apply D.some | apply D.both | apply D.atPair | apply dAdd)
  obtain ⟨h,mh,ev⟩ := select hr (by
    intro a ma
    obtain ⟨t,e⟩ := amount_gap (le _ ma)
    exact ⟨_,(bank _ _).mpr t.cut,_,_,qty_at hf.1 ma,qty_at hg.1 ma,(amount_read _ _ _).mpr e⟩)
  have total : TotalE V b f h g := by
    intro a ma
    obtain ⟨x,z,fx,gz,ad⟩ := ev _ ma
    change V.atPair f a x at fx
    change V.atPair g a z at gz
    apply (amount_read _ _ _).mp
    rw [qty_val hf.1 ma,qty_val hg.1 ma,qty_val mh ma,map_at hf.1 fx,map_at hg.1 gz]
    exact ad
  refine ⟨_,⟨mh,?_⟩,total⟩
  intro a d t ma md dis un
  have mt := al.2.2.2 a d t ma md un
  apply add_left_cancel (a := qty V f t)
  rw [total _ mt,← hf.2 a d t ma md dis un,add_add_add_comm,total _ ma,total _ md]
  exact hg.2 a d t ma md dis un

theorem charge_plus (al : FieldE V i b) (hf : ChargeE V b f) (hg : ChargeE V b g) :
    ∃ h, ChargeE V b h ∧ TotalE V b f g h := by
  obtain ⟨r,hr⟩ := V.relate b (money V) (push f (V.env g))
    (fun s => ∃ x z, V.atPair (s 2) (s 0) x ∧ V.atPair (s 3) (s 0) z ∧ Add V.toSets x z (s 1))
    (by repeat' first | apply D.some | apply D.both | apply D.atPair | apply dAdd)
  obtain ⟨h,mh,ev⟩ := select hr (by
    intro a ma
    exact ⟨_,(bank _ _).mpr (qty V f a + qty V g a).cut,_,_,qty_at hf.1 ma,qty_at hg.1 ma,amount_sum _ _⟩)
  have total : TotalE V b f g h := by
    intro a ma
    obtain ⟨x,z,fx,gz,ad⟩ := ev _ ma
    change V.atPair f a x at fx
    change V.atPair g a z at gz
    apply (amount_read _ _ _).mp
    rw [qty_val hf.1 ma,qty_val hg.1 ma,qty_val mh ma,map_at hf.1 fx,map_at hg.1 gz]
    exact ad
  refine ⟨_,⟨mh,?_⟩,total⟩
  intro a d t ma md dis un
  rw [← total _ ma,← total _ md,add_add_add_comm,hf.2 a d t ma md dis un,
    hg.2 a d t ma md dis un,total _ (al.2.2.2 _ _ _ ma md un)]

theorem charge_decompose (al : FieldE V i b) (hf : ChargeE V b f) (hg : ChargeE V b g)
    (hh : ChargeE V b h) (le : ∀ a, V.mem a b → qty V f a ≤ qty V g a + qty V h a) :
    ∃ u v, ChargeE V b u ∧ ChargeE V b v ∧ TotalE V b u v f ∧ BelowE V b u g ∧ BelowE V b v h := by
  obtain ⟨u,mu⟩ := minor_map al hf hg
  have cu := minor_charge al hf hg mu
  have bound := fun a ma => minor_monotone al hf hg mu (a := a) ma
  obtain ⟨v,cv,tot⟩ := charge_minus al cu hf fun a m => (bound _ m).1
  refine ⟨u,v,cu,cv,tot,fun a m => (bound _ m).2,fun a ma => ?_⟩
  apply le_of_add_le_add_left (a := qty V u a)
  rw [tot _ ma,add_comm (qty V u a)]
  apply amount_inf_add (mu.2 _ ma).2
  rintro _ ⟨z,mz,rfl⟩
  have h1 := le _ (inO al ma mz)
  have h2 := charge_le al hh ma (inO al ma mz) fun x m => ((onO _ _ _ _).mp m).1
  unfold tariff
  rw [← charge_split al hf ma mz,add_comm (qty V h a),add_assoc]
  exact add_le_add_right (h1.trans (add_le_add le_rfl h2)) _

end
end IU11121.Spectra.FreshRows
