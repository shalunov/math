import IU11121OldRationals
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {a₁ T₁ A₁ B₁ D₁ J₁ C₁ x₁ y₁ v₁ : W.obj}
         {a₂ T₂ A₂ B₂ D₂ J₂ C₂ x₂ y₂ v₂ : W'.obj}

theorem cut_base (sq : ProdSet V.toSets V.omega V.omega Q)
    (ca : Cut W.toSets a₁) : W.sub a₁ (R.old Q) := by
  intro z m
  obtain ⟨q,⟨u,v,⟨hu,hv,_,rfl⟩,_⟩,rfl⟩ := positive_old R (ca.2.1 z m).1
  exact (lift_mem R _ _).mpr ((prod_mem sq).mpr ⟨hu,hv⟩)

theorem Matches.move (m : Matches R R' Y x₁ x₂) {t : W.obj} (h : W.mem t x₁) :
    ∃ a, R.old a = t ∧ W'.mem (R'.old a) x₂ := by
  obtain ⟨a,_,rfl⟩ := (R.membership _ _).mp (m.1 _ h)
  exact ⟨_,rfl,(m.2.2 a).mp h⟩

theorem Matches.cut (m : Matches R R' Q x₁ x₂) (h : Cut W.toSets x₁) : Cut W'.toSets x₂ := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨u,hu,n⟩ := h.1
    obtain ⟨q,p,rfl⟩ := positive_old R hu
    exact ⟨_,(old_positive R' q).mpr p,mt (m.2.2 q).mpr n⟩
  · intro u hu
    obtain ⟨q,rfl,mq⟩ := m.symm.move hu
    obtain ⟨p,v,mv,lt⟩ := h.2.1 _ mq
    obtain ⟨r,rfl,mr⟩ := m.move mv
    exact ⟨(old_positive R' q).mpr ((old_positive R q).mp p),
      _,mr,(old_rat_lt R' q r).mpr ((old_rat_lt R q r).mp lt)⟩
  intro u v hu hv lt
  obtain ⟨q,p,rfl⟩ := positive_old R' hu
  obtain ⟨r,rfl,mr⟩ := m.symm.move hv
  exact (m.2.2 q).mp (h.2.2 _ _ ((old_positive R q).mpr p) mr
    ((old_rat_lt R q r).mpr ((old_rat_lt R' q r).mp lt)))

theorem old_unit (R : RandomOver V W k) {o : W.obj} (unit : UnitOne W.toSets o) (q : V.obj) :
    W.mem (R.old q) o ↔ PosRat V.toSets q ∧ RatLT V.toSets q (V.ordered V.one V.one) := by
  have one : R.old V.one = W.one := by unfold Sets.one; rw [lift_succ,lift_empty]
  rw [unit,old_positive,← one,← lift_ordered,old_rat_lt]

theorem Matches.inside (m : Matches R R' Q x₁ x₂)
    {i₁ : W.obj} {i₂ : W'.obj}
    (int₁ : Interval W.toSets i₁) (int₂ : Interval W'.toSets i₂)
    (h : W.mem x₁ i₁) : W'.mem x₂ i₂ := by
  obtain ⟨o₁,u₁,t₁⟩ := int₁
  obtain ⟨o₂,u₂,t₂⟩ := int₂
  obtain ⟨cx,nx,sub,ne⟩ := (t₁ _).mp h
  have unit (q) := (old_unit R u₁ q).trans (old_unit R' u₂ q).symm
  refine (t₂ _).mpr ⟨m.cut cx,?_,?_,?_⟩
  · intro eq
    apply nx
    apply W.laws.ext
    intro z
    refine iff_of_false ?_ (W.laws.empty_spec _)
    intro h
    obtain ⟨_,_,v⟩ := m.move h
    exact W'.laws.empty_spec _ (eq ▸ v)
  · intro z hz
    obtain ⟨q,rfl,mq⟩ := m.symm.move hz
    exact (unit q).mp (sub _ mq)
  intro eq
  apply ne
  apply W.laws.ext
  intro z
  refine ⟨sub z,?_⟩
  intro hz
  obtain ⟨q,_,rfl⟩ := positive_old R (((u₁ z).mp hz).1)
  exact (m.2.2 q).mpr (eq.symm ▸ (unit q).mp hz)

end
end IU11121.Spectra
