import IU881BlockLimits
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block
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
variable {l : N M} {c : N M} {m : Nat} {z : Real M}

theorem change_bound (p : M.mem X (NumberCuts M)) (q : M.mem Y (NumberCuts M))
    (v : M.sub X (CutOne M)) (w : M.sub Y (CutOne M)) :
    M.sub (squareChange M X Y) (CutAdd M X Y) := by
  have a := cutMul_mem p q
  have e := cut_add_increasing (show M.mem (squareChange M X Y) (NumberCuts M) from
    square_mem (separation_cut _ _)) (cutAdd_mem a a)
  rw [square_expansion p q v w] at e
  exact subChain e (cut_add_mono (square_mem p) (square_mem q) p q (weakMul p p v) (weakMul q q w))

theorem error_mem (X : M.obj) (m : Nat) (a : N M) (z : Real M) :
    M.mem (errorSum d X m a z) (NumberCuts M) :=
  tree_mem (J:=fun c => squareChange M (law d X m a c z) (raw d m a c z))
    (fun _ _ => square_mem (separation_cut _ _))

theorem error_bound (ad : AD M) (e : M.mem X (ActualBorel M)) (m : Nat) (h : Level k a)
    (z : Real M) : M.sub (errorSum d X m a z) (RationalCut M (qAdd (qOne M) (qOne M))) := by
  have p : typedOn m a (fun c => law d X m a c z) := fun _ v => (law_unit d ad e h v).r.cut _
  have q := raw_typed d ad h m z
  rw [← cut_add_rational]
  change M.sub _ (CutAdd M (CutOne M) (CutOne M))
  have s : treeSum m a (fun c => CutAdd M (law d X m a c z) (raw d m a c z)) =
      CutAdd M (CutOne M) (CutOne M) := by rw [tree_add p q,law_one d ad e h,raw_one d ad h]
  rw [← s]
  exact tree_mono (fun _ _ => square_mem (separation_cut _ _)) (fun c v => cutAdd_mem (p c v) (q c v))
    (fun c v => change_bound (p c v) (q c v) ((law_unit d ad e h v).b z) ((raw_unit d ad h v).b z))

variable {J : N M → M.obj} {label : Real M → N M}

def refinementLoss (X : M.obj) (l : N M) (m : Nat) (x : Real M) (i : N M) :=
  errorSum d X m (Cyl x (start l m i)) (observes d x)

theorem reading_lower (ad : AD M) (w : wordTable M (ActualBorel M) J)
    (x : Real M) (u : M.mem x.v (core d J l m)) {j : N M} (t : M.mem x.v (J j)) :
    ∃ q : QPos M, ∃ i, ∀ k, i ≤ k → M.sub (RationalCut M q) (reading d (J j) j l m k x) := by
  have e : ∃ t, M.mem t (CutOne M) := Classical.byContradiction fun h =>
    rational_nonzero (qOne M) (eqSub (fun t v => (h ⟨t,v⟩).elim) (subNil _))
  obtain ⟨a,s⟩ := e
  have g : cutHas (CutOne M) (qRead M a) := by
    rwa [cutHas,qCode_read (((numerical_cut_spec _).mp (cutOne_mem M)).1 _ s)]
  obtain ⟨i,v⟩ := (common d ad w x u).2.2.2 j t _ g
  exact ⟨_,i,fun k h => rational_cut_below_positive
    ((reading_unit d ad (entry w j) j l m k).r.cut x) (v k h)⟩

/-- The sum is over all 2^m next words inside each time step. Only
the parent history is selected by x. -/
theorem refinement_series (ad : AD M) (w : wordTable M (ActualBorel M) J)
    (x : Real M) (u : M.mem x.v (core d J l m)) {j : N M} (t : M.mem x.v (J j)) :
    CutSummable M (refinementLoss d (J j) l m x) := by
  obtain ⟨q,i,v⟩ := reading_lower d ad w x u t
  have e := entry w j
  have s : wordTable M (NumberCuts M) (refinementLoss d (J j) l m x) :=
    word_table (errorV d m (V.const _) (cylD (RV.const x) (startV l m (Num.norm (V.root M))))
      (RV.const _)) (fun _ => error_mem d _ _ _ _)
  apply eventual_sum_comparison s _ (fun k => error_bound d ad e m
    (k:=start l m k) ⟨x,rfl⟩ _) ((common d ad w x u).2.2.1 j) i (qMul q q)
  intro k r
  have b := rationalCut_mem q
  have y := (reading_unit d ad e j l m k).r.cut x
  have c := v k r
  have g := subChain (mulRight b y b c) (cut_left_scale_mono y b y c)
  rw [cut_mul_rational] at g
  exact subChain (mulRight (rationalCut_mem _) (cutMul_mem y y) (error_mem d _ _ _ _) g)
    (block_error d ad e j (k:=start l m k) ⟨x,rfl⟩ m _)

end IU881.Freeze.Block
