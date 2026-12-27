import IU881BlockPosterior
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

theorem bayes (ad : AD M) (e : M.mem X (ActualBorel M)) (j : N M) (h : Level k a)
    (v : belowWord m a c) (z : Real M) :
    CutMul M (post d X j a z) (law d X m a c z) =
      CutMul M (raw d m a c z) (post d X j c z) := by
  by_cases r : prefixWeight d a z = M.empty
  · obtain ⟨t,g⟩ := post_zero d ad e j a r
    obtain ⟨f,u⟩ := raw_zero d ad h v r
    rw [g,u,(post_zero d ad e j c f).2,(law_zero d ad e h v t).2,cutMul_comm (defaults j).1 (mesh_mem _)]
  have p := prefix_unit d ad a
  have q := post_unit d ad e j a
  have u := post_unit d ad e j c
  have w := raw_unit d ad h v
  have l := law_unit d ad e h v
  apply positive_cancel (p.r.cut z) (p.b z) r ((q.mul l).r.cut z) ((w.mul u).r.cut z) ((w.mul u).b z)
  rw [← cut_mul_assoc (p.r.cut z) (q.r.cut z) (l.r.cut z),post_product d ad e,
    law_product d ad e h v,← cut_mul_assoc (p.r.cut z) (w.r.cut z) (u.r.cut z),
    raw_product d ad h v,post_product d ad e]

theorem bayes_div (ad : AD M) (e : M.mem X (ActualBorel M)) (j : N M) (h : Level k a)
    (v : belowWord m a c) (r : post d X j a z ≠ M.empty) :
    law d X m a c z = ratio M (post d X j a z)
      (CutMul M (raw d m a c z) (post d X j c z)) := by
  have p := post_unit d ad e j a
  have q := law_unit d ad e h v
  rw [← bayes d ad e j h v]
  exact ratio_unique ⟨p.r.cut z,(p.mul q).r.cut z,subNil _,weakMul (p.r.cut z) (q.r.cut z) (q.b z),
    p.b z⟩ r (q.r.cut z) (q.b z) rfl

theorem tower (ad : AD M) (e : M.mem X (ActualBorel M)) (j : N M) (h : Level k a)
    (m : Nat) (z : Real M) :
    treeSum m a (fun c => CutMul M (raw d m a c z) (post d X j c z)) = post d X j a z := by
  have g : typedOn m a (fun c => law d X m a c z) := fun _ v => (law_unit d ad e h v).r.cut _
  have s := (post_unit d ad e j a).r.cut z
  refine (tree_congr (L₂:=fun c => CutMul M (post d X j a z) (law d X m a c z))
    (fun _ v => (bayes d ad e j h v z).symm)).trans ?_
  rw [tree_scale g s,law_one d ad e h,cut_mul_one s]

theorem tested_tower (ad : AD M) (e : M.mem X (ActualBorel M)) (j : N M) (h : Level k a)
    (m : Nat) (u : M.mem E (ActualBorel M)) :
    treeSum m a (fun c => railIntegral (onTape d (post d X j c)) d.μ (historyEvent d c E)) =
      railIntegral (onTape d (post d X j a)) d.μ (historyEvent d a E) := by
  have t := borel_meet e (pull_borel d.e u)
  induction m generalizing k a with
  | zero => rfl
  | succ m ih =>
    rw [treeSum,ih (child h (.inl rfl)),ih (child h (.inr rfl)),post_test d ad e j _ u,
      post_test d ad e j _ u,post_test d ad e j _ u]
    unfold markedTest marked
    rw [meet_assoc,meet_assoc,meet_assoc]
    exact (fork_mass d.m.1 (mark_fork h _) (marked_borel _ t) (marked_borel _ t)).symm

theorem bayes_error (ad : AD M) (e : M.mem X (ActualBorel M)) (j : N M) (h : Level k a)
    (v : belowWord m a c) (z : Real M) :
    M.sub (CutMul M (squareCut M (post d X j a z))
      (squareChange M (law d X m a c z) (raw d m a c z)))
      (CutMul M (raw d m a c z) (squareChange M (post d X j c z) (post d X j a z))) := by
  have p := post_unit d ad e j a
  have r := post_unit d ad e j c
  have g := law_unit d ad e h v
  have q := raw_unit d ad h v
  have u := square_mem (separation_cut (post d X j c z) (post d X j a z))
  apply subChain _ (mulRight (square_mem (q.r.cut z)) (q.r.cut z) u
    (weakMul (q.r.cut z) (q.r.cut z) (q.b z)))
  unfold squareChange
  rw [square_mul (p.r.cut z) (separation_cut _ _),square_mul (q.r.cut z) (separation_cut _ _),
    separation_scale (p.r.cut z) (g.r.cut z) (q.r.cut z) (p.b z) (g.b z) (q.b z),
    separation_scale (q.r.cut z) (r.r.cut z) (p.r.cut z) (q.b z) (r.b z) (p.b z),
    bayes d ad e j h v,cutMul_comm (p.r.cut z) (q.r.cut z)]
  exact subId _

end IU881.Freeze.Block
