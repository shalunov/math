import IU881MarkedTransport
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding

/-- An arbitrary Borel mark is retained through the next split. -/
theorem mark_fork (h : Level k a) (X : M.obj) :
    cellFork M (marked M a X) (marked M (extend a 0) X) (marked M (extend a 1) X) := by
  apply fork_intro
  · intro t
    simp only [marked,tapeMeet_spec,inputCell_spec,next_word h _ (Or.inl (rfl : (0 : N M) = 0)),
      next_word h _ (Or.inr (rfl : (1 : N M) = 1))]
    unfold bit
    split <;> tauto
  intro t v
  have g (b : N M) (r : b = 0 ∨ b = 1) (z : M.mem t (marked M (extend a b) X)) :
      b = bit (view M t) k :=
    ((next_word h _ r).mp ((inputCell_spec _ _).mp ((tapeMeet_spec _ _ _).mp z).1).2).2
  exact nz ((g _ (.inr rfl) v.2).trans (g _ (.inl rfl) v.1).symm)

theorem index_split (ad : AD M) (n j : N M) (h : Level k a) (z : Real M) :
    indexWeight d n a j z = CutAdd M (indexWeight d n (extend a 0) j z)
      (indexWeight d n (extend a 1) j z) :=
  fork_mass (section_probability d (kernel_at_data d ad) z) (mark_fork h (indexClass d n j))
    (marked_borel _ (index_borel d n j)) (marked_borel _ (index_borel d n j))

theorem refined_pair (ad : AD M) (n j : N M) (h : Level k a) (t : b = 0 ∨ b = 1) (z : Real M) :
    unitPair M (indexWeight d n a j z) (indexWeight d n (extend a b) j z) := by
  have u := index_unit d ad n a j
  have s := index_borel d n j
  have f := (mark_fork h (indexClass d n j)).2.2
  refine ⟨u.r.cut z,(index_unit d ad n (extend a b) j).r.cut z,subNil _,
    probability_mono (section_probability d (kernel_at_data d ad) z)
      (marked_borel (extend a b) s) (marked_borel a s) ?_,u.b z⟩
  rcases t with rfl|rfl
  · exact f.1
  exact f.2

def refinedBit (n a j b : N M) (z : Real M) :=
  if indexWeight d n a j z = M.empty then defaultBit b
  else ratio M (indexWeight d n a j z) (indexWeight d n (extend a b) j z)

theorem refinedBitV (n : N M) (u : Num A i) (w : Num A j) {l : Γ → N M} (s : Num A l) (v : RV A y) :
    V A (fun t => refinedBit d n (i t) (j t) (l t) (y t)) :=
  V.ite ((indexWeightV d n u w v).eq (V.const _))
    (V.ite (s.eq (Num.const 0)) (V.const _) (V.const _))
    (ratioV (indexWeightV d n u w v) (indexWeightV d n (appendD u s) w v))

theorem refined_unit (ad : AD M) (n j : N M) (h : Level k a) (t : b = 0 ∨ b = 1) :
    UnitRail M (refinedBit d n a j b) := by
  have u := (index_unit d ad n a j).r
  refine ⟨CutRails.branch (u.eq (fixedRails (numerical_zero M))) (fixedRails (defaults b).1)
    (u.quot (index_unit d ad n (extend a b) j).r),fun z => ?_⟩
  unfold refinedBit
  split
  · exact (defaults _).2
  exact ratio_bounded (refined_pair d ad n j h t z)

theorem refined_product (ad : AD M) (n j : N M) (h : Level k a) (t : b = 0 ∨ b = 1) (z : Real M) :
    CutMul M (indexWeight d n a j z) (refinedBit d n a j b z) =
      indexWeight d n (extend a b) j z := by
  have c := refined_pair d ad n j h t z
  by_cases r : indexWeight d n a j z = M.empty
  · rw [(ratio_zero c r).1,cutMul_comm c.1 ((refined_unit d ad n j h t).r.cut z),r,
      cut_mul_zero ((refined_unit d ad n j h t).r.cut z)]
  rw [refinedBit,ite_eq_right r]
  exact ratio_exact c

theorem positive_cancel (u : M.mem X (NumberCuts M)) (s : M.sub X (CutOne M))
    (v : X ≠ M.empty) (t : M.mem Y (NumberCuts M)) (w : M.mem Z (NumberCuts M))
    (b : M.sub Z (CutOne M)) (h : CutMul M X Y = CutMul M X Z) : Y = Z := by
  have r := mass_cancel u v s t w b (by rw [h]; exact subId _)
  exact eqSub r (mass_cancel u v s w t (subChain r b) (by rw [h]; exact subId _))

theorem refined_one (ad : AD M) (n j : N M) (h : Level k a) (z : Real M) :
    CutAdd M (refinedBit d n a j 0 z) (refinedBit d n a j 1 z) = CutOne M := by
  by_cases g : indexWeight d n a j z = M.empty
  · rw [refinedBit,refinedBit,ite_eq_left g,ite_eq_left g,defaultBit,defaultBit,
      ite_eq_left rfl,ite_eq_right nz,cut_add_zero (cutOne_mem M)]
  have s := index_unit d ad n a j
  have r := (refined_unit d ad n j h (Or.inl (rfl : (0 : N M) = 0))).r.cut z
  have t := (refined_unit d ad n j h (Or.inr (rfl : (1 : N M) = 1))).r.cut z
  apply positive_cancel (s.r.cut z) (s.b z) g (cutAdd_mem r t) (cutOne_mem M) (subId _)
  rw [cut_left_distrib (s.r.cut z) r t,refined_product d ad n j h (.inl rfl),
    refined_product d ad n j h (.inr rfl),cut_mul_one (s.r.cut z)]
  exact (index_split d ad n j h z).symm

theorem refined_test (ad : AD M) (n j : N M) (h : Level k a) (t : b = 0 ∨ b = 1)
    (e : M.mem E (ActualBorel M)) :
    railIntegral (onTape d (refinedBit d n a j b)) d.μ (markedTest d (marked M a (indexClass d n j)) E) =
      read M d.μ (markedTest d (marked M (extend a b) (indexClass d n j)) E) := by
  have s := index_borel d n j
  rw [marked_transport d ad (marked_borel a s) e (refined_unit d ad n j h t)]
  change railIntegral (fun z => CutMul M (indexWeight d n a j z) (refinedBit d n a j b z)) _ _ = _
  rw [show (fun z => CutMul M (indexWeight d n a j z) (refinedBit d n a j b z)) =
    indexWeight d n (extend a b) j from funext (refined_product d ad n j h t)]
  exact (observation_tested_event d ad e (marked_borel (extend a b) s)).1

end IU881.Freeze
