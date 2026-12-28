import IU11121RowsLawLine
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


def UpperGraph (V : ZFCModel.{0}) (d L f : V.obj) :=
  V.Map f d (money V) ∧
  (∀ g, V.mem g L → BelowE V d g f) ∧
  ∀ a q, V.mem a d → V.mem q (qty V f a).val → ∃ g, V.mem g L ∧ V.mem q (qty V g a).val

theorem point_sup (sd : Sigma V.toSets p d) (mp : V.mem p e)
    (all : ∀ g, V.mem g L → PartLaw V i d e ρ F g) :
    ∃ f, UpperGraph V d L f := by
  obtain ⟨r,hr⟩ := V.relate d (money V) (V.env L)
    (fun s => ∀ q, V.mem q (s 1) ↔ ∃ g t, V.mem g (s 2) ∧ V.atPair g (s 0) t ∧ V.mem q t)
    (by int16410)
  obtain ⟨f,mf,ev⟩ := select hr (by
    intro a ma
    obtain ⟨S,cs⟩ := V.cut (money V) (push L (V.env a))
      (fun s => ∃ g, V.mem g (s 1) ∧ V.atPair g (s 2) (s 0)) (by int16410)
    have codes : Codes V S (fun t => ∃ g, V.mem g L ∧ qty V g a = t) := by
      intro z
      rw [cs]
      constructor
      · rintro ⟨_,g,mg,gz⟩
        change V.atPair g a z at gz
        have m := (all g mg).1.1
        exact ⟨_,(qty_val m ma).trans (map_at m gz),_,mg,rfl⟩
      rintro ⟨t,rfl,g,mg,rfl⟩
      exact ⟨(bank _ _).mpr (qty V g a).cut,g,mg,qty_at (all _ mg).1.1 ma⟩
    obtain ⟨x,bnd,read⟩ := amount_sup codes (qty V ρ p) (by
      rintro _ ⟨g,mg,rfl⟩
      have law := all g mg
      exact (charge_le (sigma_field sd) law.1 sd.2.1 ma (event_subset sd ma)).trans
        (law.2.2.1 _ mp))
    refine ⟨_,(bank _ _).mpr x.cut,fun q => ?_⟩
    constructor
    · intro m
      obtain ⟨_,⟨g,mg,rfl⟩,mem⟩ := read q m
      exact ⟨g,_,mg,qty_at (all _ mg).1.1 ma,mem⟩
    rintro ⟨g,t,mg,gt,m⟩
    change V.atPair g a t at gt
    have mp' := (all _ mg).1.1
    apply bnd _ ⟨g,mg,rfl⟩ q
    rw [qty_val mp' ma,map_at mp' gt]
    exact m)
  refine ⟨f,mf,?_,?_⟩
  · intro g mg a ma q mq
    rw [qty_val mf ma]
    exact (ev _ ma q).mpr ⟨_,_,mg,qty_at (all _ mg).1.1 ma,mq⟩
  intro a q ma m
  rw [qty_val mf ma] at m
  obtain ⟨g,t,mg,pair,mt⟩ := (ev _ ma q).mp m
  change V.atPair g a t at pair
  have mm := (all _ mg).1.1
  exact ⟨_,mg,by rw [qty_val mm ma,map_at mm pair];exact mt⟩

theorem upper_le (up : UpperGraph V d L f) (ma : V.mem a d) {z : Amount V}
    (le : ∀ g, V.mem g L → qty V g a ≤ z) : qty V f a ≤ z := by
  intro q m
  obtain ⟨g,mg,mq⟩ := up.2.2 _ _ ma m
  exact le _ mg q mq

theorem upper_plus (up : UpperGraph V d L f) (ma : V.mem a d) {x z : Amount V}
    (ne : ∃ g, V.mem g L)
    (le : ∀ g, V.mem g L → x+qty V g a ≤ z) : x+qty V f a ≤ z := by
  obtain ⟨g,mg⟩ := ne
  apply add_sup (P := fun t => ∃ h, V.mem h L ∧ qty V h a = t) ⟨_,g,mg,rfl⟩
  · intro q m
    obtain ⟨h,mh,u⟩ := up.2.2 _ _ ma m
    exact ⟨_,⟨_,mh,rfl⟩,u⟩
  rintro _ ⟨h,mh,rfl⟩
  exact le h mh

end
end IU11121.Spectra.FreshRows
