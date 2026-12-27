import IU881OtherDistance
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

def tapeDistance (x z : Real M) (k : N M) :=
  CutAdd M (squareChange M (realised d k 0 x) (realised d k 0 z))
    (squareChange M (realised d k 1 x) (realised d k 1 z))

def rowOverflow (s : N M → M.obj) :=
  ∀ i : N M, ∃ k, cutHas (SumTo M (wordGraph M s) k) (qRead M i.v)

theorem row_bounded {s : N M → M.obj} (w : wordTable M (NumberCuts M) s) :
    ¬ rowOverflow s ↔ CutSummable M s := by
  constructor
  · intro h
    obtain ⟨i,v⟩ := not_forall.mp h
    exact ⟨w,qRead M i.v,rational_not_mem (countableCutSum_mem w.1) (fun t => v
      ((countableCutSum_has _ _).mp t))⟩
  rintro ⟨_,q,h⟩ v
  obtain ⟨k,z⟩ := v (cp q.num q.den)
  change cutHas _ (qRead M (qCode q)) at z
  rw [qRead_code] at z
  exact qLt_irrefl _ ((rationalCut_has _ _).mp (h _ ((countableCutSum_has _ _).mpr ⟨k,z⟩)))

theorem tapeDistanceV {z : Γ → Real M} (s : RV A y) (t : RV A z) (h : Num A i) :
    V A (fun a => tapeDistance d (y a) (z a) (i a)) := by
  have c (b : N M) := square_change_V (digit_code d h (Num.const b) s) (digit_code d h (Num.const b) t)
  exact vCutOp false (c 0) (c 1)

theorem distance_bank (x z : Real M) : wordTable M (NumberCuts M) (tapeDistance d x z) :=
  word_table (tapeDistanceV d (RV.const x) (RV.const z) (Num.norm (V.root M))) (fun _ =>
    cutAdd_mem (square_mem (separation_cut _ _)) (square_mem (separation_cut _ _)))

theorem overflowD {z : Γ → Real M} (s : RV A y) (t : RV A z) :
    D A (fun a => rowOverflow (tapeDistance d (y a) (z a))) := by
  apply D.allN
  apply D.exN
  have v : V A (fun a => wordGraph M (tapeDistance d (y a) (z a))) :=
    vgraph (V.const M.omega) (tapeDistanceV d s.up t.up (Num.norm (V.last A)))
  exact (qReadV (Num.norm (V.last A)).v).up.mem (vSumTo v.up.up (Num.norm (V.last A.up)))

theorem tape_distance_symm (x z : Real M) : tapeDistance d x z = tapeDistance d z x := by
  funext k
  unfold tapeDistance squareChange
  rw [separation_symm ((realised_rails d k 0).cut x) ((realised_rails d k 0).cut z),
    separation_symm ((realised_rails d k 1).cut x) ((realised_rails d k 1).cut z)]

theorem tape_distance_bound (x z : Real M) (k : N M) :
    M.sub (tapeDistance d x z k) (RationalCut M (qAdd (qOne M) (qOne M))) := by
  have a (b : N M) := (realised_unit d k b).r.cut
  have t (b : N M) := (realised_unit d k b).b
  have c (b : N M) := separation_bound (a b x) (a b z) (t b x) (t b z)
  have u (b : N M) := subChain (weakMul (separation_cut _ _) (separation_cut _ _) (c b)) (c b)
  rw [← cut_add_rational]
  exact cut_add_mono (square_mem (separation_cut _ _)) (square_mem (separation_cut _ _))
    (cutOne_mem M) (cutOne_mem M) (u 0) (u 1)

theorem tape_distance_triangle (x y z : Real M) (k : N M) :
    M.sub (tapeDistance d x y k)
      (twiceCut M (CutAdd M (tapeDistance d z x k) (tapeDistance d z y k))) := by
  let l (x y : Real M) (b : N M) := squareChange M (realised d k b x) (realised d k b y)
  have c (x y b) : M.mem (l x y b) (NumberCuts M) := square_mem (separation_cut _ _)
  have r (b) := cutAdd_mem (c z x b) (c z y b)
  have t (b : N M) := (realised_unit d k b).b
  have a (b : N M) := (realised_unit d k b).r.cut
  have h (b) := squared_triangle (a b x) (a b y) (a b z) (t b x) (t b y) (t b z)
  unfold tapeDistance
  rw [← twice_rotate (c z x 0) (c z y 0) (c z x 1) (c z y 1)]
  exact cut_add_mono (c x y 0) (c x y 1) (cutAdd_mem (r 0) (r 0)) (cutAdd_mem (r 1) (r 1))
    (h 0) (h 1)

theorem distance_trans {x y z : Real M} (r : CutSummable M (tapeDistance d x z))
    (s : CutSummable M (tapeDistance d z y)) : CutSummable M (tapeDistance d x y) := by
  rw [tape_distance_symm] at r
  have a := r.add s
  apply eventual_sum_comparison (distance_bank d x y) _ (tape_distance_bound d x y) (a.add a) 0 (qOne M)
  intro i _
  have h := distance_bank d x y
  exact subChain (show M.sub (CutMul M (CutOne M) (tapeDistance d x y i)) (tapeDistance d x y i)
    from by rw [unitMul ((accSum h.1 h.2).term i)]; exact subId _) (tape_distance_triangle d x y z i)

end IU881.Freeze
