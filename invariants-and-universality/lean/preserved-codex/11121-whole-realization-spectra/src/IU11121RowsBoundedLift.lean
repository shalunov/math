import IU11121RowsMoreLine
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


theorem more_union (sd : FieldE V i d) (lc : Line V c) (all : ∀ g, V.mem g c → More V i b d μ h g)
    (ne : ∃ g, V.mem g c) : More V i b d μ h (V.sUnion c) := by
  obtain ⟨e,ed,mp⟩ := line_map lc all
  obtain ⟨g,mg⟩ := ne
  obtain ⟨j,sj,bj,_,hg,cg,_⟩ := all _ mg
  have gu := le_sup (sup_rule _ _) mg
  have je : V.sub j e := fun _ m => (map_extends cg.1 mp gu m).1
  refine ⟨e,⟨fun _ m => sd.1 _ (ed _ m),je _ sj.2.1,?_,?_⟩,
    fun _ m => je _ (bj _ m),ed,fun _ m => gu _ (hg _ m),⟨mp,?_⟩,?_⟩
  · intro a t u ma mt dif
    obtain ⟨_,_,sf,fw,cf,_,af,tf⟩ := line_pair lc all mp ma mt
    exact (map_extends cf.1 mp fw (sf.2.2.1 _ _ _ af tf dif)).1
  · intro a t u ma mt un
    obtain ⟨_,_,sf,fw,cf,_,af,tf⟩ := line_pair lc all mp ma mt
    exact (map_extends cf.1 mp fw (sf.2.2.2 _ _ _ af tf un)).1
  · intro a t u ma mt dis un
    obtain ⟨_,_,sf,fw,cf,_,af,tf⟩ := line_pair lc all mp ma mt
    have k := sf.2.2.2 _ _ _ af tf un
    rw [← (map_extends cf.1 mp fw af).2,← (map_extends cf.1 mp fw tf).2,
      ← (map_extends cf.1 mp fw k).2]
    exact cf.2 _ _ _ af tf dis un
  intro a ma
  obtain ⟨_,_,_,fw,cf,l,af,_⟩ := line_pair lc all mp ma ma
  rw [← (map_extends cf.1 mp fw af).2]
  exact l _ af

theorem dominated_extension (al : FieldE V i b) (sd : FieldE V i d) (sub : V.sub b d)
    (pr : ChargeE V d μ) (hh : ChargeE V b h) (le : BelowE V b h μ) :
    ∃ g, ChargeE V d g ∧ BelowE V d g μ ∧ ∀ a, V.mem a b → qty V g a = qty V h a := by
  obtain ⟨G,ev⟩ := more_set al sd pr h
  have m := (ev h).mpr ⟨b,al,fun _ m => m,sub,fun _ m => m,hh,le⟩
  obtain ⟨g,mg,top⟩ := maximal m (by
    intro w mw
    obtain ⟨_,_,_,_,l,_⟩ := (ev w).mp mw
    exact l) (fun c cg lc ne => (ev _).mpr (more_union sd lc (fun _ m => (ev _).mp (cg _ m)) ne))
  obtain ⟨e,se,_,ed,hg,cg,lg⟩ := (ev _).mp mg
  have eq : e = d := by
    apply sub_eq ed
    intro a ma
    obtain ⟨j,w,sj,ej,aj,jd,cw,lw,gw⟩ := extend_charge_one se sd ed pr ma cg lg
    have bj : V.sub b j := fun _ m => ej _ (map_extends hh.1 cg.1 hg m).1
    have mem := (ev w).mpr ⟨j,sj,bj,jd,fun _ m => gw _ (hg _ m),cw,lw⟩
    have eqw := top w mem gw
    subst w
    exact (map_extends cw.1 cg.1 (fun _ m => m) aj).1
  subst e
  exact ⟨g,cg,lg,fun _ m => (map_extends hh.1 cg.1 hg m).2.symm⟩

end
end IU11121.Spectra.FreshRows
