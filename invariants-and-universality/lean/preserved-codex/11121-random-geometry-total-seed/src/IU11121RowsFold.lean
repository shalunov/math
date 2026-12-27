import IU11121RowsNested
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


def LowMass (V : ZFCModel.{0}) (i b μ o ω e u T P s a : V.obj) :=
  V.mem a b ∧ LowerSet V i a ∧
  (∀ z, V.mem z i → (V.mem z a ↔ FoldTest V e u T s z)) ∧
  ∃ w, V.atPair μ a w ∧ V.sub s ω ∧ ∀ z, V.mem z o → (V.mem z w ↔ FoldTest V e u P s z)

theorem fold_zero (V : ZFCModel.{0}) (u T z : V.obj) :
    FoldTest V V.empty u T V.empty z ↔ u = V.empty := by
  constructor
  · intro h
    by_contra ne
    obtain ⟨j,m,_⟩ := h.2 ne
    exact V.laws.empty_spec _ m
  exact fun e => ⟨fun _ _ m => (V.laws.empty_spec _ m).elim,fun h => (h e).elim⟩

theorem fold_events {P : V.obj} (lb : Leb V.toSets i b μ)
    (rows : ∀ j, V.mem j V.omega →
      ∃ a, V.mem a b ∧ LowerSet V i a ∧
        (∀ z, V.mem z i → (V.mem z a ↔ V.atPair T j z)) ∧
        ∀ z, V.mem z (V.app μ i) → (V.mem z (V.app μ a) ↔ V.atPair P j z))
    (fin : FiniteSubset V.toSets s V.omega) (u : V.obj) :
    ∃ a, V.mem a b ∧ LowerSet V i a ∧
      (∀ z, V.mem z i → (V.mem z a ↔ FoldTest V V.empty u T s z)) ∧
      ∀ z, V.mem z (V.app μ i) → (V.mem z (V.app μ a) ↔ FoldTest V V.empty u P s z) := by
  have pr := lb.2.1
  obtain ⟨_,mm⟩ := pr.2.1
  obtain ⟨H,hH⟩ := V.cut (V.power V.omega)
    (push i (push b (push μ (push (V.app μ i) (push V.omega (push V.empty
      (push u (push T (V.env P)))))))))
    (fun z => ∃ a, LowMass V (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7)
      (z 8) (z 9) (z 0) a) (by unfold LowMass LowerSet FoldTest;sets16410)
  have read (t) : V.mem t H ↔ V.sub t V.omega ∧
      ∃ a, V.mem a b ∧ LowerSet V i a ∧
        (∀ z, V.mem z i → (V.mem z a ↔ FoldTest V V.empty u T t z)) ∧
        ∀ z, V.mem z (V.app μ i) → (V.mem z (V.app μ a) ↔ FoldTest V V.empty u P t z) := by
    rw [hH,V.laws.power_spec]
    refine and_congr_right fun sub => ?_
    constructor
    · rintro ⟨a,ma,da,eq,w,e,_,r⟩
      exact ⟨a,ma,da,eq,by rw [map_at mm e];exact r⟩
    rintro ⟨a,ma,da,eq,r⟩
    exact ⟨a,ma,da,eq,_,(mm.2 _ ma).2,sub,r⟩
  suffices V.mem s H from ((read s).mp this).2
  refine finite_induction H ?_ ?_ fin
  · refine (read _).mpr ⟨(finite_zero V _).1,?_⟩
    by_cases h : u = V.empty
    · exact ⟨i,pr.1.2.1,fun _ _ m _ _ => m,fun z m => by rw [fold_zero];exact iff_of_true m h,
        fun z m => by rw [fold_zero];exact iff_of_true m h⟩
    refine ⟨V.empty,sigma_empty pr.1,fun _ _ _ m => (V.laws.empty_spec _ m).elim,
      fun z _ => ?_,fun z _ => ?_⟩
    · rw [fold_zero];exact iff_of_false (V.laws.empty_spec _) h
    rw [pr.2.2.2.1,fold_zero];exact iff_of_false (V.laws.empty_spec _) h
  intro t j ft mj _ mt
  obtain ⟨_,a,ma,da,xa,ya⟩ := (read _).mp mt
  obtain ⟨e,me,de,xe,ye⟩ := rows _ mj
  obtain ⟨w,mw,dw,xw,yw⟩ := combine_nested lb ma me da de u
  refine (read _).mpr ⟨fun z m => ((V.adjoin_iff _ _ _).mp m).elim (ft.1 z)
    (fun e => e.symm ▸ mj),w,mw,dw,?_,?_⟩
  · intro z m
    rw [xw,fold_step,xa z m,xe z m]
  intro z m
  rw [yw,fold_step,ya z m,ye z m]

end
end IU11121.Spectra.FreshRows
