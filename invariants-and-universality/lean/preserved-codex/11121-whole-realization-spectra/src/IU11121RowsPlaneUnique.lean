import IU11121RowsRectangleDynkin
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


theorem unique_joint_bits (bi : BorelI V.toSets i b) (prod : Product V.toSets i b i b p d)
    (pr : Probability V.toSets p d ρ) (pn : Probability V.toSets p d ν)
    (mar : FirstMarginal V.toSets b i μ ρ) (man : FirstMarginal V.toSets b i μ ν)
    (bits : ∀ a q w z, V.mem a b → (∀ y, V.mem y w ↔ V.mem y i ∧ ¬ V.mem q y) →
      ProdSet V.toSets a w z → V.app ρ z = V.app ν z) :
    ∀ t, V.mem t d → V.app ρ t = V.app ν t := by
  obtain ⟨D,dyn,rd⟩ := agreement_family pr pn
  obtain ⟨s,hs⟩ := V.cut d (V.env b) (fun z =>
    ∃ u v, V.mem u (z 1) ∧ V.mem v (z 1) ∧ ProdSet V.toSets u v (z 0)) (by unfold ProdSet;sets16410)
  have ms (e) : V.mem e s ↔ ∃ u v, V.mem u b ∧ V.mem v b ∧ ProdSet V.toSets u v e :=
    (hs _).trans ⟨And.right,fun h => ⟨prod.2.2.1 _ h,h⟩⟩
  have sig := bi.2.1
  have pairs : PairClosed V s s s := by
    intro e f t me mf cap
    obtain ⟨u,v,mu,mv,h⟩ := (ms _).mp me
    obtain ⟨w,z,mw,mz,h'⟩ := (ms _).mp mf
    obtain ⟨U,mU,hU⟩ := cap_meas sig mu mw
    obtain ⟨L,mL,hL⟩ := cap_meas sig mv mz
    exact (ms _).mpr ⟨U,L,mU,mL,rectangle_inter h h' hU hL cap⟩
  have sd : V.sub s D := by
    intro z mz
    obtain ⟨a,v,ma,mv,hz⟩ := (ms _).mp mz
    obtain ⟨u,cu,eu⟩ := mar _ ma
    obtain ⟨t,ct,et⟩ := man _ ma
    rw [← same_product_set cu ct] at et
    have mu := (rd _).mpr ⟨prod.2.2.1 _ ⟨_,_,ma,sig.2.1,cu⟩,eu.trans et.symm⟩
    obtain ⟨E,de,re⟩ := right_dynkin sig dyn ⟨_,mu,cu⟩
    have house : V.sub b E := by
      apply bit_generated bi de
      intro q
      obtain ⟨w,mw,rw⟩ := complement_query bi q
      obtain ⟨l,cl⟩ := V.cartesian a w
      exact ⟨_,(re _).mpr ⟨mw,l,(rd _).mpr ⟨prod.2.2.1 _ ⟨_,_,ma,mw,cl⟩,
        bits _ _ _ _ ma rw cl⟩,cl⟩,rw⟩
    obtain ⟨l,ml,hl⟩ := ((re _).mp (house _ mv)).2
    exact same_product_set hl hz ▸ ml
  exact fun _ m => ((rd _).mp (dynkin_generated prod.2 ms pairs dyn sd _ m)).2

theorem equal_off (pr : Probability V.toSets p d ρ)
    (ma : V.mem a d) (mt : V.mem t d) (ms : V.mem s d) (zero : V.app ρ s = V.empty)
    (same : ∀ z, V.mem z p → ¬ V.mem z s → (V.mem z a ↔ V.mem z t)) :
    V.app ρ a = V.app ρ t :=
  sub_eq (V:=V) (IU11122.measure_le_off_patch pr ma mt ms zero fun _ m n => (same _ m n).mp)
    (IU11122.measure_le_off_patch pr mt ma ms zero fun _ m n => (same _ m n).mpr)

end
end IU11121.Spectra.FreshRows
