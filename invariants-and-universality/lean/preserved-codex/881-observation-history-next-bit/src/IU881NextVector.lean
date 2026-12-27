import IU881HistoryBank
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

def defaultBit (b : N M) := if b = 0 then CutOne M else M.empty

def useRatio (a b : N M) (y : Real M) :=
  Level (lo a) a ∧ (b = 0 ∨ b = 1) ∧ M.mem y.v (lawfulSet d) ∧ historyQ d a y ≠ M.empty

def nextCut (a b : N M) (y : Real M) :=
  if useRatio d a b y then ratio M (historyQ d a y) (historyQ d (extend a b) y)
  else defaultBit b

theorem defaults (b : N M) :
    M.mem (defaultBit b) (NumberCuts M) ∧ M.sub (defaultBit b) (CutOne M) := by
  unfold defaultBit
  split
  · exact ⟨cutOne_mem _,subId _⟩
  exact ⟨numerical_zero _,subNil _⟩

theorem useD (h : Num A i) (k : Num A j) (v : RV A y) :
    D A (fun t => useRatio d (i t) (j t) (y t)) :=
  (levelD h.lo h).and (((k.eq (Num.const 0)).or (k.eq (Num.const 1))).and
    ((v.v.mem (V.const _)).and ((historyV d h v).eq (V.const _)).neg))

theorem nextV (h : Num A i) (k : Num A j) (v : RV A y) :
    V A (fun t => nextCut d (i t) (j t) (y t)) :=
  V.ite (useD d h k v) (ratioV (historyV d h v) (historyV d (appendD h k) v))
    (V.ite (k.eq (Num.const 0)) (V.const _) (V.const _))

theorem next_rails (a b : N M) : CutRails M (nextCut d a b) := by
  have z : BTest M (useRatio d a b) := (test_const M _).conj
    ((test_const M _).conj ((test_mem (lawful_test d).borel).conj (zero_test d a).neg))
  exact CutRails.branch z ((history_rails d a).quot (history_rails d (extend a b)))
    (fixedRails (defaults b).1)

theorem next_bound (a b : N M) (y : Real M) : M.sub (nextCut d a b y) (CutOne M) := by
  unfold nextCut
  split
  · rename_i h
    exact ratio_bounded (child_pair d h.2.2.1 h.1 h.2.1)
  exact (defaults _).2

theorem next_default (a b : N M) (y : Real M)
    (v : ¬ M.mem y.v (lawfulSet d) ∨ historyQ d a y = M.empty) :
    nextCut d a b y = defaultBit b :=
  ite_eq_right (fun h => v.elim (fun h' => h' h.2.2.1) h.2.2.2)

theorem next_positive {y : Real M} (v : M.mem y.v (lawfulSet d))
    (h : Level n a) (z : b = 0 ∨ b = 1) (t : historyQ d a y ≠ M.empty) :
    nextCut d a b y = ratio M (historyQ d a y) (historyQ d (extend a b) y) := by
  have s : Level (lo a) a := by
    obtain ⟨x,rfl⟩ := h
    rw [Cyl,lo_tab]
    exact ⟨x,rfl⟩
  exact ite_eq_left (show useRatio d a b y from ⟨s,z,v,t⟩)

theorem next_product {y : Real M} (v : M.mem y.v (lawfulSet d))
    (h : Level n a) (z : b = 0 ∨ b = 1) :
    CutMul M (historyQ d a y) (nextCut d a b y) = historyQ d (extend a b) y := by
  have pair := child_pair d v h z
  by_cases t : historyQ d a y = M.empty
  · have o := (next_rails d a b).cut y
    rw [(ratio_zero pair t).1,cutMul_comm pair.1 o,t,cut_mul_zero o]
  rw [next_positive d v h z t]
  exact ratio_exact pair

theorem next_one (a : N M) (y : Real M) :
    CutAdd M (nextCut d a 0 y) (nextCut d a 1 y) = CutOne M := by
  have f : CutAdd M (defaultBit (M:=M) 0) (defaultBit 1) = CutOne M := by
    rw [defaultBit,defaultBit,ite_eq_left rfl,ite_eq_right nz,cut_add_zero (cutOne_mem M)]
  by_cases t : useRatio d a 0 y
  · obtain ⟨h,_,v,k⟩ := t
    have o := history_cut d a y
    have u := history_bound d a y
    have l := (next_rails d a 0).cut y
    have r := (next_rails d a 1).cut y
    have c := cutAdd_mem l r
    have e : CutMul M (historyQ d a y) (CutAdd M (nextCut d a 0 y) (nextCut d a 1 y)) =
        CutMul M (historyQ d a y) (CutOne M) := by
      rw [cut_left_distrib o l r,next_product d v h (.inl rfl),next_product d v h (.inr rfl),
        cut_mul_one o]
      exact (lawful_split d v h).symm
    have j := cutOne_mem M
    have s := mass_cancel o k u c j (subId _) (by rw [e]; exact subId _)
    exact eqSub s (mass_cancel o k u j c s (by rw [e]; exact subId _))
  have z : ¬ useRatio d a 1 y := fun w => t ⟨w.1,.inl rfl,w.2.2⟩
  rw [nextCut,nextCut,ite_eq_right t,ite_eq_right z]
  exact f

end IU881.Freeze
