import IU881CellBalance

/-! Internal division of a marked mass by its cell mass. Form the union
of all lower cuts whose product fits. Positive denominators cancel by
bounded nonabsorption. On null cells the chosen value is literally zero. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU862.Native.Arithmetic IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5300000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {f g : Γ → M.obj}
         {d l r s : M.obj}

def fitting (M : Model.{u}) (d l : M.obj) :=
  cut M (NumberCuts M) (fun r => M.sub (CutMul M d r) l)

theorem fitting_mem (d l r : M.obj) :
    M.mem r (fitting M d l) ↔ M.mem r (NumberCuts M) ∧ M.sub (CutMul M d r) l :=
  mem_cut _ (dsub (vCutOp true (V.const d) (V.root M)) (V.const l)) _

def ratio (M : Model.{u}) (d l : M.obj) :=
  if d = M.empty then M.empty else M.sUnion (fitting M d l)

theorem ratioV (a : V A f) (b : V A g) :
    V A (fun t => ratio M (f t) (g t)) := by
  have v : V A (fun t => fitting M (f t) (g t)) :=
    vcut (V.const _) (dsub (vCutOp true a.up (V.last A)) b.up)
  exact V.ite (a.eq (V.const _)) (V.const _) v.su

theorem ratio_mem (h : d ≠ M.empty) (l t : M.obj) :
    M.mem t (ratio M d l) ↔
      ∃ r, M.mem r (NumberCuts M) ∧ M.sub (CutMul M d r) l ∧ M.mem t r := by
  rw [ratio,ite_eq_right h,M.union_spec]
  exact exists_congr fun r => by rw [fitting_mem,and_assoc]

theorem ratio_cut (M : Model.{u}) (d l : M.obj) : M.mem (ratio M d l) (NumberCuts M) := by
  by_cases h : d = M.empty
  · rw [ratio,ite_eq_left h]
    exact numerical_zero M
  apply (numerical_cut_spec _).mpr
  refine ⟨?_,?_,?_⟩
  · intro x a
    obtain ⟨r,b,_,t⟩ := (ratio_mem h l x).mp a
    exact ((numerical_cut_spec _).mp b).1 _ t
  · intro x y a b z
    obtain ⟨r,c,f,t⟩ := (ratio_mem h l y).mp b
    exact (ratio_mem h l x).mpr ⟨r,c,f,((numerical_cut_spec _).mp c).2.1 _ _ a t z⟩
  intro x a
  obtain ⟨r,b,f,t⟩ := (ratio_mem h l x).mp a
  obtain ⟨y,c,z⟩ := ((numerical_cut_spec _).mp b).2.2 _ t
  exact ⟨y,(ratio_mem h l y).mpr ⟨r,b,f,c⟩,z⟩

theorem ratio_fits (a : M.mem d (NumberCuts M)) (h : d ≠ M.empty) (l : M.obj) :
    M.sub (CutMul M d (ratio M d l)) l := by
  have b := ratio_cut M d l
  intro x z
  have c := qCode_read (((numerical_cut_spec _).mp (cutMul_mem a b)).1 _ z)
  have k : cutHas (CutMul M d (ratio M d l)) (qRead M x) := by rwa [cutHas,c]
  obtain ⟨u,v,b1,b2,t⟩ := (cutMul_has a b _).mp k
  obtain ⟨r,g,f,w⟩ := (ratio_mem h l _).mp b2
  rw [← c]
  exact f _ ((cutMul_has a g _).mpr ⟨u,v,b1,w,t⟩)

theorem reserve_gap (a : M.mem l (NumberCuts M)) (b : M.mem r (NumberCuts M))
    (e : ¬ M.sub l r) : ∃ q, M.sub (CutAdd M r (RationalCut M q)) l := by
  apply Classical.byContradiction
  intro no
  apply e
  intro x t
  have c := qCode_read (((numerical_cut_spec _).mp a).1 _ t)
  have k : cutHas l (qRead M x) := by rwa [cutHas,c]
  rw [← c]
  exact Classical.byContradiction fun bad => no (cut_gap_reserve a b k bad)

theorem mass_cancel (a : M.mem d (NumberCuts M)) (h : d ≠ M.empty)
    (b : M.sub d (CutOne M)) (c : M.mem r (NumberCuts M)) (f : M.mem s (NumberCuts M))
    (u : M.sub s (CutOne M)) (v : M.sub (CutMul M d r) (CutMul M d s)) : M.sub r s := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨q,g⟩ := reserve_gap c f bad
  have t := rationalCut_mem q
  have small := cut_left_scale_mono a f (cutOne_mem M) u
  rw [cut_mul_one a] at small
  have z : ∃ x, M.mem x d := by
    apply Classical.byContradiction
    intro no
    exact h (M.ext _ _ fun x => ⟨fun w => (no ⟨x,w⟩).elim,fun w => (M.empty_spec x w).elim⟩)
  obtain ⟨x,w⟩ := z
  have y : cutHas d (qRead M x) := by
    rwa [cutHas,qCode_read (((numerical_cut_spec _).mp a).1 _ w)]
  have k := cut_left_scale_mono t (rationalCut_mem _) a (rational_cut_below_positive a y)
  rw [cut_mul_rational,cutMul_comm t a] at k
  have m := cut_left_scale_mono a (cutAdd_mem f t) c g
  rw [cut_left_distrib a f t] at m
  have l := cutMul_mem a f
  have inc := cut_add_mono l (rationalCut_mem _) l (cutMul_mem a t) (fun _ i => i) k
  exact cut_not_absorb_positive l (fun j i => b j (small j i)) _ (fun j i => v j (m j (inc j i)))

theorem ratio_bounded (v : unitPair M d l) : M.sub (ratio M d l) (CutOne M) := by
  by_cases h : d = M.empty
  · rw [ratio,ite_eq_left h]
    exact fun x i => (M.empty_spec x i).elim
  obtain ⟨a,_,_,e,b⟩ := v
  apply mass_cancel a h b (ratio_cut M d l) (cutOne_mem M) (fun _ t => t)
  rw [cut_mul_one a]
  exact fun j i => e j (ratio_fits a h l j i)

theorem ratio_zero (v : unitPair M d l) (h : d = M.empty) :
    l = M.empty ∧ ratio M d l = M.empty :=
  ⟨M.ext _ _ fun x => ⟨h ▸ v.2.2.2.1 x, v.2.2.1 x⟩,ite_eq_left h⟩

theorem ratio_exact (v : unitPair M d l) : CutMul M d (ratio M d l) = l := by
  have u := ratio_bounded v
  by_cases h : d = M.empty
  · obtain ⟨z,y⟩ := ratio_zero v h
    rw [y,cut_mul_zero v.1,z]
  obtain ⟨a,b,_,_,c⟩ := v
  have r := ratio_cut M d l
  have t := cutMul_mem a r
  have s : M.sub l (CutMul M d (ratio M d l)) := by
    apply Classical.byContradiction
    intro no
    obtain ⟨q,f⟩ := reserve_gap b t no
    have g := rationalCut_mem q
    have m := cut_left_scale_mono g a (cutOne_mem M) c
    rw [cut_mul_one g,cutMul_comm g a] at m
    have e : M.sub (CutMul M d (CutAdd M (ratio M d l) (RationalCut M q))) l := by
      rw [cut_left_distrib a r g]
      have k := cut_add_mono t (cutMul_mem a g) t g (fun _ i => i) m
      exact fun j i => f j (k j i)
    exact cut_not_absorb_positive r u q (fun j i =>
      (ratio_mem h l j).mpr ⟨_,cutAdd_mem r g,e,i⟩)
  exact M.ext _ _ fun j => ⟨ratio_fits a h l j,s j⟩

theorem ratio_unique (v : unitPair M d l) (h : d ≠ M.empty)
    (c : M.mem r (NumberCuts M)) (b : M.sub r (CutOne M))
    (e : CutMul M d r = l) : r = ratio M d l := by
  have f := ratio_exact v
  have u := ratio_bounded v
  have a := v.1
  have k := v.2.2.2.2
  exact M.ext _ _ fun j => ⟨mass_cancel a h k c (ratio_cut M d l) u
    (by rw [e,f]; exact fun _ i => i) j,
    mass_cancel a h k (ratio_cut M d l) c b (by rw [e,f]; exact fun _ i => i) j⟩

end IU881.Freeze
