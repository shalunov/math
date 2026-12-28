import IU11121RowsWindow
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


def TraceField (V : ZFCModel.{0}) (a b t : V.obj) :=
  ∃ u, V.mem u b ∧ TracesOn V a t u

theorem trace_old (mu : V.mem u b) : TraceField V a b u :=
  ⟨_,mu,fun _ _ => Iff.rfl⟩

theorem trace_diff (al : FieldE V i b) (st : TraceField V a b t) (su : TraceField V a b u)
    (dif : Diff V.toSets t u v) : TraceField V a b v := by
  obtain ⟨x,mx,rx⟩ := st
  obtain ⟨y,my,ry⟩ := su
  refine ⟨_,inO al mx my,fun z mz => ?_⟩
  rw [dif,onO,rx z mz,ry z mz]

theorem trace_join (al : FieldE V i b) (st : TraceField V a b t) (su : TraceField V a b u)
    (un : UnionOf V.toSets t u v) : TraceField V a b v := by
  obtain ⟨x,mx,rx⟩ := st
  obtain ⟨y,my,ry⟩ := su
  refine ⟨_,inJ al mx my,fun z mz => ?_⟩
  rw [un,onJ,rx z mz,ry z mz]

theorem split_field (al : FieldE V i b) (sd : FieldE V i d) (sub : V.sub b d)
    (ma : V.mem a d) :
    ∃ e, FieldE V i e ∧ V.sub b e ∧ V.mem a e ∧ V.sub e d ∧
      ∀ t, V.mem t e → TraceField V a b t ∧ TraceField V (omitE V i a) b t := by
  obtain ⟨e,ev⟩ := V.cut d (push b (push a (V.env (omitE V i a))))
    (fun s => TraceField V (s 2) (s 1) (s 0) ∧ TraceField V (s 3) (s 1) (s 0))
    (by unfold TraceField TracesOn;int16410)
  have ed : V.sub e d := fun _ m => ((ev _).mp m).1
  have be : V.sub b e := fun _ m => (ev _).mpr ⟨sub _ m,trace_old m,trace_old m⟩
  have parts (t) (m : V.mem t e) := ((ev _).mp m).2
  refine ⟨_,⟨fun _ m => sd.1 _ (ed _ m),be _ al.2.1,?_,?_⟩,be,?_,ed,parts⟩
  · intro x y z mx my dif
    exact (ev _).mpr ⟨sd.2.2.1 _ _ _ (ed _ mx) (ed _ my) dif,
      trace_diff al (parts _ mx).1 (parts _ my).1 dif,trace_diff al (parts _ mx).2 (parts _ my).2 dif⟩
  · intro x y z mx my un
    exact (ev _).mpr ⟨sd.2.2.2 _ _ _ (ed _ mx) (ed _ my) un,
      trace_join al (parts _ mx).1 (parts _ my).1 un,trace_join al (parts _ mx).2 (parts _ my).2 un⟩
  exact (ev _).mpr ⟨ma,⟨i,al.2.1,fun z m => iff_of_true m (field_sub sd ma z m)⟩,
    ⟨V.empty,inE al,fun z m => iff_of_false ((onO _ _ _ z).mp m).2 (V.laws.empty_spec z)⟩⟩

theorem extend_charge_one (al : FieldE V i b) (sd : FieldE V i d) (sub : V.sub b d)
    (pr : ChargeE V d μ) (ma : V.mem a d) (hh : ChargeE V b h) (le : BelowE V b h μ) :
    ∃ e w, FieldE V i e ∧ V.sub b e ∧ V.mem a e ∧ V.sub e d ∧
      ChargeE V e w ∧ BelowE V e w μ ∧ V.sub h w := by
  obtain ⟨e,se,be,ae,ed,parts⟩ := split_field al sd sub ma
  obtain ⟨f,g,cf,cg,tot,lf,lg⟩ := restrict_parts al sd sub pr ma hh le
  obtain ⟨u,cu,ru,lu⟩ := restricted_descent al sd se pr cf lf fun _ m => (parts _ m).1
  obtain ⟨v,cv,rv,lv⟩ := restricted_descent al sd se pr cg lg fun _ m => (parts _ m).2
  obtain ⟨w,cw,sw⟩ := charge_plus se cu cv
  refine ⟨_,_,se,be,ae,ed,cw,?_,?_⟩
  · intro t mt
    have eq : meetE V t (omitE V i a) = omitE V t a := by
      apply V.laws.ext
      intro z
      rw [onM,onO,onO]
      exact and_congr_right fun p => and_iff_right (field_sub se mt z p)
    rw [← sw t mt]
    exact (add_le_add (lu t mt) (lv t mt)).trans_eq (by rw [eq,charge_split sd pr (ed _ mt) ma])
  intro x mx
  obtain ⟨t,mt,rfl⟩ := hh.1.1 _ mx
  have m := be _ mt
  have eq := sw t m
  rw [ru t t m mt (fun _ _ => Iff.rfl),rv t t m mt (fun _ _ => Iff.rfl),tot _ mt] at eq
  have val := congrArg Amount.val eq
  rw [qty_val hh.1 mt,qty_val cw.1 m] at val
  rw [val]
  exact (cw.1.2 _ m).2

end
end IU11121.Spectra.FreshRows
