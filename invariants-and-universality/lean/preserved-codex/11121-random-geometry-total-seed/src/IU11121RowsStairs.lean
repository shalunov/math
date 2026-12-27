import IU11121RowsRankRead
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


def Stairs (V : ZFCModel.{0}) (i F q E : V.obj) :=
  ∀ j t, V.atPair E j t ↔ V.mem j V.omega ∧ V.mem t i ∧
    ∃ r, V.atPair F j r ∧ IsThreshold V r t ∧ V.mem q t

theorem stairs (V : ZFCModel.{0}) (i F q : V.obj) : ∃ E, Stairs V i F q E := by
  obtain ⟨E,hE⟩ := V.relate V.omega i (push F (V.env q))
    (fun z => ∃ r, V.atPair (z 2) (z 0) r ∧ IsThreshold V r (z 1) ∧ V.mem (z 3) (z 1))
    (by unfold IsThreshold; repeat' first | apply dLow | apply D.some | apply D.both | apply D.atPair | apply D.orderedEq | apply D.every | apply D.iff | apply D.atom)
  exact ⟨E,rel_all hE⟩

theorem stairs_unique (mf : V.Map F V.omega Q) (st : Stairs V i F q E)
    (ha : V.atPair E j a) (hb : V.atPair E j b) : a = b := by
  obtain ⟨_,_,_,fr,tr,_⟩ := (st _ _).mp ha
  obtain ⟨_,_,_,fs,ts,_⟩ := (st _ _).mp hb
  exact threshold_unique tr (((map_at mf fs).symm.trans (map_at mf fr)) ▸ ts)

theorem stairs_old (sq : ProdSet V.toSets V.omega V.omega Q)
    (mf : V.Map F V.omega Q) (of' : V.Onto F V.omega Q) (st : Stairs V i F q E)
    (int : Interval V.toSets i) (mx : V.mem x i) :
    V.mem q x ↔ ∃ j t, V.mem j V.omega ∧ V.atPair E j t ∧ V.sub t x := by
  constructor
  · intro m
    obtain ⟨r,t,mr,mt,tr,qt,tx⟩ := lower_threshold int mx m sq
    obtain ⟨j,mj,rfl⟩ := of' _ mr
    exact ⟨j,t,mj,(st _ _).mpr ⟨mj,mt,_,(mf.2 _ mj).2,tr,qt⟩,tx⟩
  rintro ⟨j,t,_,e,s⟩
  obtain ⟨_,_,_,_,_,qt⟩ := (st _ _).mp e
  exact s _ qt

theorem stairs_new (R : RandomOver V W k) {i' x' : W.obj}
    (sq : ProdSet V.toSets V.omega V.omega Q)
    (mf : V.Map F V.omega Q) (of' : V.Onto F V.omega Q) (st : Stairs V i F q E)
    (int : Interval V.toSets i) (int' : Interval W.toSets i') (mx : W.mem x' i') :
    W.mem (R.old q) x' ↔ ∃ j t, V.mem j V.omega ∧ V.atPair E j t ∧ W.sub (R.old t) x' := by
  constructor
  · intro h
    obtain ⟨o,uo,cut⟩ := int
    obtain ⟨w,uw,cut'⟩ := int'
    obtain ⟨cx,_,xo⟩ := (cut' _).mp mx
    obtain ⟨pq,r,mr,qr⟩ := cx.2.1 _ h
    obtain ⟨s,ps,rfl⟩ := positive_old R (cx.2.1 _ mr).1
    obtain ⟨a,b,ap,bp,rfl⟩ := read_pos ps
    have mu := xo.1 _ mr
    rw [← carry_unit R uo uw,lift_mem] at mu
    obtain ⟨t,wt⟩ := low_set a b
    have qt := (wt _).mpr ⟨(old_positive R _).mp pq,(old_rat_lt R _ _).mp qr⟩
    have tx : W.sub (R.old t) x' := by
      intro z mz
      obtain ⟨v,mv,rfl⟩ := (R.membership _ _).mp mz
      exact cx.2.2 _ _ ((old_positive R _).mpr ((wt _).mp mv).1) mr
        ((old_rat_lt R _ _).mpr ((wt _).mp mv).2)
    have to' := sub_old R (b := o) (a := t) (by
      rw [carry_unit R uo uw]
      exact join_sub (V := W) tx xo.1)
    have mt := (cut _).mpr ⟨weight_cut bp wt,weight_pos ap bp wt,to',
      fun e => xo.2 (sub_eq (V := W) xo.1 (by rw [← carry_unit R uo uw,← e];exact tx))⟩
    have ms : V.mem (frac a b) Q := (sq _).mpr ⟨_,_,a.num,b.num,rfl⟩
    obtain ⟨j,mj,eq⟩ := of' _ ms
    exact ⟨j,t,mj,(st _ _).mpr ⟨mj,mt,_,(mf.2 _ mj).2,by rw [eq];exact ⟨_,_,rfl,wt⟩,qt⟩,tx⟩
  rintro ⟨j,t,_,e,s⟩
  obtain ⟨_,_,_,_,_,qt⟩ := (st _ _).mp e
  exact s _ ((lift_mem R _ _).mpr qt)

end
end IU11121.Spectra.FreshRows
