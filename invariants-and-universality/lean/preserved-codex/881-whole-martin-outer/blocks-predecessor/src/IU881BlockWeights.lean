import IU881BlockSum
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

def mass (X : M.obj) (a : N M) := kernelSection d (marked M a X)

def fraction (M : Model.{u}) (D N F : M.obj) :=
  if D = M.empty then F else ratio M D N

theorem fractionV {h : Γ → M.obj} (u : V A f) (v : V A g) (t : V A h) :
    V A (fun r => fraction M (f r) (g r) (h r)) :=
  V.ite (u.eq (V.const _)) t (ratioV u v)

theorem fraction_unit (p : CutRails M P) (q : CutRails M Q)
    (h : ∀ z, unitPair M (P z) (Q z)) (u : M.mem F (NumberCuts M)) (v : M.sub F (CutOne M)) :
    UnitRail M (fun z => fraction M (P z) (Q z) F) := by
  refine ⟨CutRails.branch (p.eq (fixedRails (numerical_zero M))) (fixedRails u) (p.quot q),fun z => ?_⟩
  unfold fraction
  split
  · exact v
  exact ratio_bounded (h z)

theorem fraction_product (v : unitPair M X Y) (f : M.mem F (NumberCuts M)) :
    CutMul M X (fraction M X Y F) = Y := by
  unfold fraction
  split
  · rename_i e
    rw [(ratio_zero v e).1,cutMul_comm v.1 f,e,cut_mul_zero f]
  exact ratio_exact v

theorem massV (e : V A f) (u : Num A i) (v : RV A y) :
    V A (fun t => mass d (f t) (i t) (y t)) :=
  ((V.const (kernelGraph d)).rd v.v).rd (vTapeMeet (inputCellV u) e)

theorem mass_unit (ad : AD M) (e : M.mem X (ActualBorel M)) (a : N M) :
    UnitRail M (mass d X a) := section_unit d (kernel_at_data d ad) (marked_borel a e)

theorem mass_top (a : N M) : mass d (IU882.C M) a = prefixWeight d a := by
  rw [mass,marked,meet_top (prefix_borel a)]
  rfl

theorem mass_tree (ad : AD M) (e : M.mem X (ActualBorel M)) (h : Level k a)
    (m : Nat) (z : Real M) : treeSum m a (fun c => mass d X c z) = mass d X a z := by
  induction m generalizing k a with
  | zero => rfl
  | succ _ ih =>
    rw [treeSum,ih (child h (.inl rfl)),ih (child h (.inr rfl))]
    exact (fork_mass (section_probability d (kernel_at_data d ad) z) (mark_fork h X)
      (marked_borel _ e) (marked_borel _ e)).symm

theorem leaf_pair (ad : AD M) (e : M.mem X (ActualBorel M)) (h : Level k a)
    (v : belowWord m a c) (z : Real M) : unitPair M (mass d X a z) (mass d X c z) :=
  ⟨(mass_unit d ad e _).r.cut z,(mass_unit d ad e _).r.cut z,subNil _,
    probability_mono (section_probability d (kernel_at_data d ad) z)
      (marked_borel _ e) (marked_borel _ e) (fun t u => by
        obtain ⟨i,g⟩ := (tapeMeet_spec _ _ _).mp u
        exact (tapeMeet_spec _ _ _).mpr ⟨leaf_sub h v t i,g⟩),(mass_unit d ad e _).b z⟩

/-- Distribution on all complete next-block cylinders under the mark X.
The zero-parent convention is uniform on the full block alphabet. -/
def law (X : M.obj) (m : Nat) (a c : N M) (z : Real M) :=
  fraction M (mass d X a z) (mass d X c z) (mesh (width M m))

theorem lawV (m : Nat) (e : V A f) (u : Num A i) (s : Num A j) (v : RV A y) :
    V A (fun t => law d (f t) m (i t) (j t) (y t)) :=
  fractionV (massV d e u v) (massV d e s v) (V.const _)

theorem law_unit (ad : AD M) (e : M.mem X (ActualBorel M)) (h : Level k a)
    (v : belowWord m a c) : UnitRail M (law d X m a c) :=
  fraction_unit (mass_unit d ad e a).r (mass_unit d ad e c).r
    (leaf_pair d ad e h v) (mesh_mem _) (mesh_unit _)

theorem law_product (ad : AD M) (e : M.mem X (ActualBorel M)) (h : Level k a)
    (v : belowWord m a c) (z : Real M) :
    CutMul M (mass d X a z) (law d X m a c z) = mass d X c z :=
  fraction_product (leaf_pair d ad e h v z) (mesh_mem _)

theorem law_zero (ad : AD M) (e : M.mem X (ActualBorel M)) (h : Level k a)
    (v : belowWord m a c) (r : mass d X a z = M.empty) :
    mass d X c z = M.empty ∧ law d X m a c z = mesh (width M m) :=
  ⟨(ratio_zero (leaf_pair d ad e h v z) r).1,ite_eq_left r⟩

theorem law_one (ad : AD M) (e : M.mem X (ActualBorel M)) (h : Level k a) (m : Nat) (z : Real M) :
    treeSum m a (fun c => law d X m a c z) = CutOne M := by
  by_cases r : mass d X a z = M.empty
  · exact (tree_congr (L₂:=fun _ => mesh (width M m)) (fun _ v =>
      (law_zero d ad e h v r).2)).trans (tree_one a m)
  have q : typedOn m a (fun c => law d X m a c z) := fun c v => (law_unit d ad e h v).r.cut z
  have g := mass_unit d ad e a
  apply positive_cancel (g.r.cut z) (g.b z) r (tree_mem q) (cutOne_mem M) (subId _)
  rw [← tree_scale q (g.r.cut z),cut_mul_one (g.r.cut z)]
  exact (tree_congr (L₂:=fun c => mass d X c z) (fun _ v =>
    law_product d ad e h v z)).trans (mass_tree d ad e h m z)

theorem law_test (ad : AD M) (e : M.mem X (ActualBorel M)) (h : Level k a)
    (v : belowWord m a c) (u : M.mem E (ActualBorel M)) :
    railIntegral (onTape d (law d X m a c)) d.μ (markedTest d (marked M a X) E) =
      read M d.μ (markedTest d (marked M c X) E) := by
  rw [marked_transport d ad (marked_borel a e) u (law_unit d ad e h v)]
  change railIntegral (fun z => CutMul M (mass d X a z) (law d X m a c z)) _ _ = _
  rw [show (fun z => CutMul M (mass d X a z) (law d X m a c z)) =
    mass d X c from funext (law_product d ad e h v)]
  exact (observation_tested_event d ad u (marked_borel c e)).1

end IU881.Freeze.Block
