import IU881BlockVariance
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

theorem secondV (e : V A f) (t : Num A j) (u : Num A i) (v : RV A y) :
    V A (fun r => second d (f r) (j r) (i r) (y r)) := squareV (postV d e t u v)

theorem energyV (m : Nat) (e : V A f) (t : Num A j) (u : Num A i) (v : RV A y) :
    V A (fun r => energy d (f r) (j r) m (i r) (y r)) :=
  treeV m u (K:=fun r c => CutMul M (raw d m (i r) c (y r))
    (squareChange M (post d (f r) (j r) c (y r)) (post d (f r) (j r) (i r) (y r))))
    (fun s => vCutOp true (lawV d m (V.const (IU882.C M)) u s v)
      (square_change_V (postV d e t s v) (postV d e t u v)))

theorem errorV (m : Nat) (e : V A f) (u : Num A i) (v : RV A y) :
    V A (fun r => errorSum d (f r) m (i r) (y r)) :=
  treeV m u (K:=fun r c => squareChange M (law d (f r) m (i r) c (y r)) (raw d m (i r) c (y r)))
    (fun s => square_change_V (lawV d m e u s v) (lawV d m (V.const (IU882.C M)) u s v))

theorem second_unit (ad : AD M) (e : M.mem X (ActualBorel M)) (j a : N M) :
    UnitRail M (second d X j a) := (post_unit d ad e j a).square

theorem energy_unit (ad : AD M) (e : M.mem X (ActualBorel M)) (j : N M)
    (h : Level k a) (m : Nat) : UnitRail M (energy d X j m a) := by
  have g (c : N M) := (post_unit d ad e j c).change (post_unit d ad e j a)
  refine ⟨tree_rails (J:=fun c z => CutMul M (raw d m a c z)
    (squareChange M (post d X j c z) (post d X j a z)))
    (fun c v => ((raw_unit d ad h v).mul (g c)).r),fun z => ?_⟩
  exact tree_expectation_bound (raw_typed d ad h m z)
    (p₂:=fun c => squareChange M (post d X j c z) (post d X j a z))
    (fun c _ => (g c).r.cut z) (raw_one d ad h m z) (fun c _ => (g c).b z)

def area (X : M.obj) (j : N M) (m : Nat) (a : N M) (z : Real M) :=
  treeSum m a (fun c => CutMul M (prefixWeight d c z) (second d X j c z))

theorem prefix_sum (ad : AD M) (h : Level k a) (m : Nat) (z : Real M) :
    treeSum m a (fun c => prefixWeight d c z) = prefixWeight d a z := by
  simpa only [mass_top] using mass_tree d ad (actualBorel_sigma M).2.1 h m z

theorem area_unit (ad : AD M) (e : M.mem X (ActualBorel M)) (j : N M) (h : Level k a)
    (m : Nat) : UnitRail M (area d X j m a) := by
  have p (c) := prefix_unit d ad c
  have r (c) := second_unit d ad e j c
  refine ⟨tree_rails (J:=fun c z => CutMul M (prefixWeight d c z) (second d X j c z))
    (fun c _ => ((p c).mul (r c)).r),fun z => ?_⟩
  have v := (p a).b z
  rw [← prefix_sum d ad h m z] at v
  exact subChain (tree_mono (fun c _ => ((p c).mul (r c)).r.cut z)
    (fun c _ => (p c).r.cut z) (fun c _ => weakMul ((p c).r.cut z) ((r c).r.cut z) ((r c).b z))) v

theorem area_decompose (ad : AD M) (e : M.mem X (ActualBorel M)) (j : N M) (h : Level k a)
    (m : Nat) (z : Real M) :
    area d X j m a z = CutAdd M (CutMul M (prefixWeight d a z) (energy d X j m a z))
      (CutMul M (prefixWeight d a z) (second d X j a z)) := by
  have f := (prefix_unit d ad a).r.cut z
  have g (c) := (second_unit d ad e j c).r.cut z
  have b : typedOn m a (fun c => CutMul M (raw d m a c z) (second d X j c z)) :=
    fun c v => cutMul_mem (raw_typed d ad h m z c v) (g c)
  rw [← cut_left_distrib f ((energy_unit d ad e j h m).r.cut z) (g a),variance d ad e j h m,
    ← tree_scale b f]
  apply tree_congr
  intro c v
  rw [← cut_mul_assoc f (raw_typed d ad h m z c v) (g c),raw_product d ad h v]

theorem along_energy (ad : AD M) (e : M.mem X (ActualBorel M)) (j : N M) (m : Nat) (k : N M) :
    UnitRail M (alongHistory d (energy d X j m) k) :=
  along_unit d (J:=energy d X j m) (fun u v => energyV d m (V.const X) (Num.const j) u v)
    k (fun _ h => energy_unit d ad e j h m)

theorem along_second (ad : AD M) (e : M.mem X (ActualBorel M)) (j k : N M) :
    UnitRail M (alongHistory d (second d X j) k) :=
  along_unit d (J:=second d X j) (fun u v => secondV d (V.const X) (Num.const j) u v)
    k (fun a _ => second_unit d ad e j a)

end IU881.Freeze.Block
