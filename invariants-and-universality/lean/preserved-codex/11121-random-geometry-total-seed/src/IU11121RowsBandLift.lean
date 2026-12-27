import IU11121RowsBands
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


theorem carry_unit (R : RandomOver V W k) {y' : W.obj} (u : UnitOne V.toSets x)
    (u' : UnitOne W.toSets y') : R.old x = y' := by
  apply W.laws.ext
  intro z
  constructor
  · intro m
    obtain ⟨q,mq,rfl⟩ := (R.membership _ _).mp m
    exact (old_unit R u' q).mpr ((u q).mp mq)
  intro m
  obtain ⟨q,_,rfl⟩ := positive_old R ((u' _).mp m).1
  exact (lift_mem R _ _).mpr ((u q).mpr ((old_unit R u' q).mp m))

theorem carry_charge (R : RandomOver V W k)
    (mf : V.Map f V.omega Q) (ss : V.sub s V.omega) (o u z : V.obj) :
    Charge W (R.old f) (R.old o) (R.old u) (R.old s) (R.old z) ↔
      Charge V f o u s z := by
  have eq (j) (mj : V.mem j s) :
      (W.mem (W.app (R.old f) (R.old j)) (R.old o) →
        RatLT W.toSets (R.old z) (W.app (R.old f) (R.old j))) ↔
      (V.mem (V.app f j) o → RatLT V.toSets z (V.app f j)) := by
    rw [(lift_map R mf).2 _ (ss _ mj),lift_mem,old_rat_lt]
  have em : R.old u = W.empty ↔ u = V.empty := by
    rw [← lift_empty R]
    exact ⟨R.inj _ _,congrArg _⟩
  unfold Charge
  rw [em,old_ne]
  constructor
  · refine fun h => ⟨fun e j mj => (eq j mj).mp (h.1 e _ ((lift_mem R _ _).mpr mj)),?_⟩
    intro ne
    obtain ⟨j,mj,hit⟩ := h.2 ne
    obtain ⟨a,ma,rfl⟩ := (R.membership _ _).mp mj
    exact ⟨a,ma,(eq a ma).mp hit⟩
  rintro ⟨h,g⟩
  constructor
  · intro e j mj
    obtain ⟨a,ma,rfl⟩ := (R.membership _ _).mp mj
    exact (eq a ma).mpr (h e a ma)
  intro ne
  obtain ⟨j,mj,hit⟩ := g ne
  exact ⟨_,(lift_mem R _ _).mpr mj,(eq j mj).mpr hit⟩

theorem lift_finite (R : RandomOver V W k) (fin : FiniteSubset V.toSets s V.omega) :
    FiniteSubset W.toSets (R.old s) W.omega := by
  obtain ⟨L,list,_⟩ := lists V
  exact ((list.lift R) _).mp ((lift_mem R _ _).mpr ((list _).mpr fin))

theorem compare_band (R : RandomOver V W k) {i' b' μ' : W.obj}
    (lb : Leb V.toSets i b μ) (lb' : Leb W.toSets i' b' μ')
    (sq : ProdSet V.toSets V.omega V.omega Q)
    (mf : V.Map f V.omega Q) (onto : V.Onto f V.omega Q)
    (fin : FiniteSubset V.toSets s V.omega) (u : V.obj) :
    ∃ a a', V.mem a b ∧ W.mem a' b' ∧ LowerSet V i a ∧ LowerSet W i' a' ∧
      (∀ z, V.mem z i → (V.mem z a ↔ Band V f u s z)) ∧
      (∀ z, W.mem z i' → (W.mem z a' ↔ Band W (R.old f) (R.old u) (R.old s) z)) ∧
      R.old (V.app μ a) = W.app μ' a' := by
  obtain ⟨a,ma,da,xa,ya⟩ := band_event lb sq mf onto fin u
  have sq' := lift_set_product R sq
  have map := (lift_map R mf).1
  rw [lift_omega] at sq' map
  obtain ⟨a',ma',da',xa',ya'⟩ := band_event lb' sq' map (onto_lift R mf onto) (lift_finite R fin) (R.old u)
  refine ⟨a,a',ma,ma',da,da',xa,xa',?_⟩
  have pr := lb.2.1
  have pr' := lb'.2.1
  have sub := IU11122.measure_mono pr ma pr.1.2.1 ((V.laws.power_spec _ _).mp (pr.1.1 _ ma))
  have sub' := IU11122.measure_mono pr' ma' pr'.1.2.1 ((W.laws.power_spec _ _).mp (pr'.1.1 _ ma'))
  have unit := carry_unit R pr.2.2.2.2.1 pr'.2.2.2.2.1
  apply W.laws.ext
  intro z
  by_cases m : W.mem z (W.app μ' i')
  · obtain ⟨q,mq,rfl⟩ := (R.membership _ _).mp (unit.symm ▸ m)
    rw [lift_mem,ya q mq,ya' _ m,← unit,carry_charge R mf fin.1]
  exact iff_of_false (fun h => m (unit ▸ lift_sub R sub _ h)) (mt (sub' _) m)

end
end IU11121.Spectra.FreshRows
