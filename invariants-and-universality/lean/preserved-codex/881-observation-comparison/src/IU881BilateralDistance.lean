import IU881TriangleCut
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

theorem term_graph {s : N M → M.obj} (w : wordTable M (NumberCuts M) s) :
    V (base M) (fun z => s (asN M z)) := by
  have e : (fun z => s (asN M z)) = (fun z => read M (wordGraph M s) (asN M z).v) :=
    funext fun z => (w.2 _).symm
  rw [e]
  exact (V.const _).rd (Num.norm (V.root M)).v

theorem CutSummable.add {s t : N M → M.obj} (a : CutSummable M s) (b : CutSummable M t) :
    CutSummable M (fun k => CutAdd M (s k) (t k)) := by
  obtain ⟨v,p,r⟩ := a
  obtain ⟨w,q,u⟩ := b
  have i := accSum v.1 v.2
  have j := accSum w.1 w.2
  have y := accAdd i j
  have z : wordTable M (NumberCuts M) (fun k => CutAdd M (s k) (t k)) :=
    word_table (vCutOp false (term_graph v) (term_graph w)) y.term
  refine ⟨z,qAdd p q,?_⟩
  rw [← cut_add_rational]
  intro x h
  obtain ⟨k,g⟩ := (countableCutSum_has _ _).mp h
  rw [accEq (accSum z.1 z.2) y (fun _ => rfl) k] at g
  exact cut_add_mono (i.value k) (j.value k) (rationalCut_mem _) (rationalCut_mem _)
    (fun _ l => r _ ((countableCutSum_has _ _).mpr ⟨k,l⟩))
    (fun _ l => u _ ((countableCutSum_has _ _).mpr ⟨k,l⟩)) _ g

def changeVector (n k : N M) (x : Real M) :=
  CutAdd M (squareChange M (realised d k 0 x) (realised d k 0 (orbitFlip n x)))
    (squareChange M (realised d k 1 x) (realised d k 1 (orbitFlip n x)))

theorem change_code (n : N M) : RailBank M (changeVector d n) := by
  intro Γ A i y u v
  have f (z : Γ → Real M) (w : RV A z) (b : N M) :=
    nextV d (cylD w u) (Num.const b) (observationV d.G d.B w)
  have t := orbitFlip_rv n v
  exact vCutOp false (square_change_V (f _ v 0) (f _ t 0)) (square_change_V (f _ v 1) (f _ t 1))

theorem change_cut (n k : N M) (x : Real M) :
    M.mem (changeVector d n k x) (NumberCuts M) ∧
    M.sub (changeVector d n k x) (RationalCut M (qAdd (qOne M) (qOne M))) := by
  have m (b : N M) := square_mem (separation_cut (realised d k b x) (realised d k b (orbitFlip n x)))
  have h (b : N M) := separation_bound ((realised_rails d k b).cut x)
    ((realised_rails d k b).cut (orbitFlip n x)) (next_bound d _ _ _) (next_bound d _ _ _)
  have u (b : N M) := subChain (weakMul (separation_cut _ _) (separation_cut _ _) (h b)) (h b)
  rw [← cut_add_rational]
  exact ⟨cutAdd_mem (m 0) (m 1),cut_add_mono (m 0) (m 1) (cutOne_mem M) (cutOne_mem M) (u 0) (u 1)⟩

def selectedError (n k b : N M) (x : Real M) :=
  squareChange M (selectedBit d n k b x) (realised d k b x)

theorem change_le (ad : AD M) (x : Real M) (s : M.mem x.v (bilateralSet d n)) (v : n < k) :
    M.sub (changeVector d n k x)
      (twiceCut M (CutAdd M (distancePath d n (flipIndex d n x) k x)
        (distancePath d n (flipIndex d n (orbitFlip n x)) k (orbitFlip n x)))) := by
  let z := orbitFlip n x
  have c (b : N M) (y : Real M) : M.mem (selectedError d n k b y) (NumberCuts M) :=
    square_mem (separation_cut _ _)
  have h (b : N M) (t : b = 0 ∨ b = 1) :
      M.sub (squareChange M (realised d k b x) (realised d k b z))
        (twiceCut M (CutAdd M (selectedError d n k b x) (selectedError d n k b z))) := by
    obtain ⟨a,l⟩ := selected_cut d ad n k t x
    unfold selectedError z
    rw [← bilateral_refinement d ad t v x s]
    exact squared_triangle ((realised_rails d k b).cut x) ((realised_rails d k b).cut _)
      a (next_bound d _ _ _) (next_bound d _ _ _) l
  have m (b : N M) := square_mem (separation_cut (realised d k b x) (realised d k b z))
  have r (b : N M) := cutAdd_mem (c b x) (c b z)
  have g := cut_add_mono (m 0) (m 1) (cutAdd_mem (r 0) (r 0)) (cutAdd_mem (r 1) (r 1))
    (h 0 (.inl rfl)) (h 1 (.inr rfl))
  exact (twice_rotate (c 0 x) (c 0 z) (c 1 x) (c 1 z)) ▸
    (show M.sub (changeVector d n k x) (CutAdd M (twiceCut M (CutAdd M (selectedError d n k 0 x)
      (selectedError d n k 0 z))) (twiceCut M (CutAdd M (selectedError d n k 1 x)
      (selectedError d n k 1 z)))) from g)

theorem comparison_series (ad : AD M) (n : N M) (x : Real M) (s : M.mem x.v (bilateralSet d n)) :
    CutSummable M (fun k => changeVector d n k x) := by
  obtain ⟨a,b⟩ := (bilateral_mem d n x).mp s
  have p (z : Real M) (u : M.mem z.v (forwardSet d n)) :=
    refinement_comparison d ad n z ((tapeMeet_spec _ _ _).mp u).1
  have h := (p x a).add (p _ b)
  have y : wordTable M (NumberCuts M) (fun k => changeVector d n k x) :=
    word_table (change_code d n (Num.norm (V.root M)) (RV.const x)) (fun k => (change_cut d n k x).1)
  apply eventual_sum_comparison y _ (fun k => (change_cut d n k x).2) (h.add h) (S n) (qOne M)
  intro k t
  exact subChain (show M.sub (CutMul M (CutOne M) (changeVector d n k x)) (changeVector d n k x)
    from by rw [unitMul (change_cut d n k x).1]; exact subId _) (change_le d ad x s (Sle.mp t))

end IU881.Freeze
