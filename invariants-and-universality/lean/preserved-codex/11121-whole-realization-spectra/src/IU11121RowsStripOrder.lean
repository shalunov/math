import IU11121RowsSliceOrder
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


def StripLE (V : ZFCModel.{0}) (e ρ a ν t : V.obj) :=
  ∀ u, V.mem u e → qty V ρ (meetE V u a) ≤ qty V ν (meetE V u t)

theorem strip_split (al : FieldE V p d) (cρ : ChargeE V d ρ)
    (mu : V.mem u d) (mv : V.mem v d) (ma : V.mem a d) :
    qty V ρ (meetE V (meetE V u v) a) + qty V ρ (meetE V (omitE V u v) a) =
      qty V ρ (meetE V u a) := by
  apply cρ.2 _ _ _ (inM al (inM al mu mv) ma) (inM al (inO al mu mv) ma)
  · intro x
    simp only [onM,onO]
    tauto
  intro x
  simp only [onM,onO]
  tauto

theorem strip_dom (pr : Probability V.toSets p d ρ) (mu : V.mem u d)
    (ma : V.mem a d) (mt : V.mem t d) (ms : V.mem s d) (zero : V.app ρ s = V.empty)
    (le : ∀ x, V.mem x u → V.mem x a → ¬ V.mem x t → V.mem x s) :
    qty V ρ (meetE V u a) ≤ qty V ρ (meetE V u t) := by
  have m := (probability_charge pr).1
  have al := sigma_field pr.1
  change V.sub (qty V ρ _).val (qty V ρ _).val
  rw [qty_val m (inM al mu ma),qty_val m (inM al mu mt)]
  apply IU11122.measure_le_off_patch pr (inM al mu ma) (inM al mu mt) ms zero
  intro x _ no k
  obtain ⟨xu,xa⟩ := (onM _ _ _ _).mp k
  exact (onM _ _ _ _).mpr ⟨xu,Classical.byContradiction fun n => no (le _ xu xa n)⟩

theorem strip_join (law : Law V i b μ p d ρ) (pr : Probability V.toSets p d ν)
    (be : BaseField V b i e) (se : Sigma V.toSets p e) (ed : V.sub e d)
    (tot : FullOrder V i L) (mz : V.mem z d) (ma : V.mem a d) (mt : V.mem t d)
    (sa : SortedRows V i L a) (st : SortedRows V i L t)
    (ha : StripLE V e ρ a ν z) (ht : StripLE V e ρ t ν z) :
    StripLE V e ρ (joinE V a t) ν z := by
  obtain ⟨v,mv,one,two⟩ := slice_order law be tot ma mt sa st
  have al := sigma_field pr.1
  have ae' := sigma_field se
  have vd := ed _ mv
  have mj := inJ al ma mt
  intro u mu
  have ud := ed _ mu
  rw [← strip_split al (probability_charge law.2.2.1) ud vd mj,
      ← strip_split al (probability_charge pr) ud vd mz]
  refine add_le_add (le_trans ?_ (ha _ (inM ae' mu mv))) (le_trans ?_ (ht _ (inO ae' mu mv)))
  · apply strip_dom law.2.2.1 (inM al ud vd) mj ma (inM al (inO al mt ma) vd) two
    intro x
    simp only [onM,onO,onJ]
    tauto
  apply strip_dom law.2.2.1 (inO al ud vd) mj mt (inM al (inO al ma mt) (inO al al.2.1 vd)) one
  intro x k
  have xp := event_subset se mu _ ((onO _ _ _ _).mp k).1
  rw [onO] at k
  simp only [onM,onO,onJ]
  tauto

end
end IU11121.Spectra.FreshRows
