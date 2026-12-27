import IU881MotionSum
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

variable (T₁ : Motion l m)

def loss (x : Real M) (i : N M) :=
  let a := Cyl x (start l m i)
  treeSum m a (fun c => squareChange M (raw d m a c (observes d x))
    (raw d m (T₁.image a) (T₁.image c) (observes d (T₁.go x))))

theorem lossV (v : RV A y) (s : Num A i) : V A (fun t => loss d T₁ (y t) (i t)) := by
  have p := cylD v (startV l m s)
  apply treeV m p (K:=fun t c => squareChange M
    (raw d m (Cyl (y t) (start l m (i t))) c (observes d (y t)))
    (raw d m (T₁.image (Cyl (y t) (start l m (i t)))) (T₁.image c) (observes d (T₁.go (y t)))))
  exact fun c => square_change_V (lawV d m (V.const _) p c (observationV _ _ v))
    (lawV d m (V.const _) (T₁.imageV p) (T₁.imageV c) (observationV _ _ (T₁.code v)))

theorem loss_mem (x : Real M) (i : N M) : M.mem (loss d T₁ x i) (NumberCuts M) := by
  unfold loss
  apply tree_mem
  exact fun _ _ => square_mem (separation_cut _ _)

theorem loss_bound (ad : AD M) (x : Real M) (i : N M) :
    M.sub (loss d T₁ x i) (RationalCut M (qAdd (qOne M) (qOne M))) := by
  let a := Cyl x (start l m i)
  have h : Level (start l m i) a := ⟨x,rfl⟩
  have h' := T₁.mapsLevel h
  let y := T₁.go x
  let A := fun c => raw d m a c (observes d x)
  let B := fun c => raw d m (T₁.image a) c (observes d y)
  have p : typedOn m a A := raw_typed d ad h m _
  have q : typedOn m (T₁.image a) B := raw_typed d ad h' m _
  have r : typedOn m a (fun c => B (T₁.image c)) := fun _ v => q _ (T₁.mapsChild h v)
  have t : treeSum m a (fun c => CutAdd M (A c) (B (T₁.image c))) =
      RationalCut M (qAdd (qOne M) (qOne M)) := by
    rw [tree_add p r,T₁.sum h q,← cut_add_rational]
    exact congrArg₂ (CutAdd M) (raw_one d ad h m _) (raw_one d ad h' m _)
  rw [← t]
  exact tree_mono (fun _ _ => square_mem (separation_cut _ _)) (fun c v => cutAdd_mem (p c v) (r c v))
    (fun c v => change_bound (p c v) (r c v) ((raw_unit d ad h v).b _)
      ((raw_unit d ad h' (T₁.mapsChild h v)).b _))

def partialLoss (x : Real M) :=
  refinementLoss d (bank d T₁ (label d T₁ x)) l m x

theorem partial_series (ad : AD M) (x : Real M) (t : M.mem x.v (side d T₁)) :
    CutSummable M (partialLoss d T₁ x) :=
  refinement_series d ad (bank_labels d T₁).1 x ((tapeMeet_spec _ _ _).mp t).1
    (((bank_labels d T₁).2 x _).mpr rfl)

def pointLoss (x : Real M) (a c : N M) :=
  squareChange M (chosen d T₁ a c x) (raw d m a c (observes d x))

theorem loss_le (ad : AD M) (e : eligible d T₁) (x : Real M)
    (t : M.mem x.v (commonSet d T₁)) (i : N M) : M.sub (loss d T₁ x i)
    (twiceCut M (CutAdd M (partialLoss d T₁ x i) (partialLoss d T₁.inv (T₁.go x) i))) := by
  let a := Cyl x (start l m i)
  have h : Level (start l m i) a := ⟨x,rfl⟩
  have h' := T₁.mapsLevel h
  let y := T₁.go x
  let A := pointLoss d T₁ x a
  let B := pointLoss d T₁.inv y (T₁.image a)
  have p : typedOn m a A := fun _ _ => square_mem (separation_cut _ _)
  have q : typedOn m (T₁.image a) B := fun _ _ => square_mem (separation_cut _ _)
  have r : typedOn m a (fun c => B (T₁.image c)) := fun _ v => q _ (T₁.mapsChild h v)
  let F := fun c => CutAdd M (A c) (B (T₁.image c))
  have s : typedOn m a F := fun c v => cutAdd_mem (p c v) (r c v)
  have z : treeSum m a F = CutAdd M (partialLoss d T₁ x i) (partialLoss d T₁.inv y i) := by
    unfold F
    rw [tree_add p r,T₁.sum h q]
    unfold B
    rw [show T₁.image a = Cyl y (start l m i) from T₁.image_cyl x i]
    rfl
  rw [twiceCut,← z,← tree_add s s]
  apply tree_mono (fun _ _ => square_mem (separation_cut _ _))
    (fun c v => cutAdd_mem (s c v) (s c v))
  intro c v
  have u := raw_unit d ad h v
  have w := raw_unit d ad h' (T₁.mapsChild h v)
  have j := chosen_unit d T₁ ad h v x
  unfold F A B pointLoss y
  rw [← agreement d T₁ ad e x t h v (own _ _)]
  exact squared_triangle (u.r.cut _) (w.r.cut _) j.1 (u.b _) (w.b _) j.2

theorem motion_series (ad : AD M) (e : eligible d T₁) (x : Real M)
    (t : M.mem x.v (commonSet d T₁)) : CutSummable M (loss d T₁ x) := by
  have v := t
  rw [commonSet,tapeMeet_spec,tapeMeet_spec,T₁.mem] at v
  have a := (partial_series d T₁ ad x v.2.1).add (partial_series d T₁.inv ad _ v.2.2)
  have w : wordTable M (NumberCuts M) (loss d T₁ x) :=
    word_table (lossV d T₁ (RV.const x) (Num.norm (V.root M))) (loss_mem d T₁ x)
  apply eventual_sum_comparison w _ (loss_bound d T₁ ad x) (a.add a) 0 (qOne M)
  intro i _
  exact subChain (show M.sub (CutMul M (CutOne M) (loss d T₁ x i)) (loss d T₁ x i)
    from by rw [unitMul (loss_mem d T₁ x i)]; exact subId _) (loss_le d T₁ ad e x t i)

end IU881.Freeze.Block
