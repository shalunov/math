import IU881BlockTables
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

variable {p₁ p₂ : N M → M.obj}

theorem tree_expectation_bound (p : typedOn m a p₁) (q : typedOn m a p₂)
    (s : treeSum m a p₁ = CutOne M) (b : ∀ c, belowWord m a c → M.sub (p₂ c) (CutOne M)) :
    M.sub (treeSum m a (fun c => CutMul M (p₁ c) (p₂ c))) (CutOne M) := by
  rw [← s]
  exact tree_mono (fun c h => cutMul_mem (p c h) (q c h)) p
    (fun c h => weakMul (p c h) (q c h) (b c h))

/-- The cross term collapses by the full child tower, without a
choice of a realized continuation. -/
theorem tree_variance (p : typedOn m a p₁) (q : typedOn m a p₂)
    (r : M.mem X (NumberCuts M)) (s : treeSum m a p₁ = CutOne M)
    (t : ∀ c, belowWord m a c → M.sub (p₂ c) (CutOne M)) (u : M.sub X (CutOne M))
    (l : treeSum m a (fun c => CutMul M (p₁ c) (p₂ c)) = X) :
    CutAdd M (treeSum m a (fun c => CutMul M (p₁ c) (squareChange M (p₂ c) X))) (squareCut M X) =
      treeSum m a (fun c => CutMul M (p₁ c) (squareCut M (p₂ c))) := by
  let E := fun c => CutMul M (p₁ c) (squareChange M (p₂ c) X)
  let J := fun c => CutMul M (p₁ c) (p₂ c)
  let B := fun c => CutMul M (J c) X
  let D := fun c => CutMul M (p₁ c) (squareCut M (p₂ c))
  let A := fun c => CutMul M (p₁ c) (squareCut M X)
  have se : typedOn m a E := fun c h => cutMul_mem (p c h) (square_mem (separation_cut _ _))
  have sj : typedOn m a J := fun c h => cutMul_mem (p c h) (q c h)
  have sb : typedOn m a B := fun c h => cutMul_mem (sj c h) r
  have sd : typedOn m a D := fun c h => cutMul_mem (p c h) (square_mem (q c h))
  have sa : typedOn m a A := fun c h => cutMul_mem (p c h) (square_mem r)
  have eq : treeSum m a (fun c => CutAdd M (E c) (CutAdd M (B c) (B c))) =
      treeSum m a (fun c => CutAdd M (D c) (A c)) := by
    apply tree_congr
    intro c h
    have g := p c h
    have f := q c h
    have z := cutMul_mem f r
    have e : M.mem (squareChange M (p₂ c) X) (NumberCuts M) := square_mem (separation_cut _ _)
    unfold E B J D A
    rw [cut_mul_assoc g f r,← cut_left_distrib g z z,← cut_left_distrib g e (cutAdd_mem z z),
      square_expansion f r (t c h) u,cut_left_distrib g (square_mem f) (square_mem r)]
  have eb : treeSum m a B = squareCut M X := (tree_right sj r).trans (congrArg (fun Y => CutMul M Y X) l)
  have ea : treeSum m a A = squareCut M X := by rw [show treeSum m a A = _ from tree_right p (square_mem r),s,unitMul (square_mem r)]
  have y : typedOn m a (fun c => CutAdd M (B c) (B c)) := fun c h => cutAdd_mem (sb c h) (sb c h)
  have v : typedOn m a (fun c => squareCut M (p₂ c)) := fun c h => square_mem (q c h)
  rw [tree_add se y,tree_add sb sb,eb,tree_add sd sa,ea,
    ← cut_add_assoc (tree_mem se) (square_mem r) (square_mem r)] at eq
  exact cancel_sum_equality (cutAdd_mem (tree_mem se) (square_mem r)) (tree_mem sd)
    (square_mem r) (tree_expectation_bound p v s
      (fun c h => subChain (weakMul (q c h) (q c h) (t c h)) (t c h)))
    (subChain (weakMul r r u) u) eq

def energy (X : M.obj) (j : N M) (m : Nat) (a : N M) (z : Real M) :=
  treeSum m a (fun c => CutMul M (raw d m a c z) (squareChange M (post d X j c z) (post d X j a z)))

def second (X : M.obj) (j a : N M) (z : Real M) := squareCut M (post d X j a z)

def errorSum (X : M.obj) (m : Nat) (a : N M) (z : Real M) :=
  treeSum m a (fun c => squareChange M (law d X m a c z) (raw d m a c z))

theorem raw_typed (ad : AD M) (h : Level k a) (m : Nat) (z : Real M) :
    typedOn m a (fun c => raw d m a c z) := fun _ v => (raw_unit d ad h v).r.cut _

theorem variance (ad : AD M) (e : M.mem X (ActualBorel M)) (j : N M) (h : Level k a)
    (m : Nat) (z : Real M) :
    CutAdd M (energy d X j m a z) (second d X j a z) =
      treeSum m a (fun c => CutMul M (raw d m a c z) (second d X j c z)) :=
  tree_variance (raw_typed d ad h m z) (p₂:=fun c => post d X j c z)
    (fun c _ => (post_unit d ad e j c).r.cut z) ((post_unit d ad e j a).r.cut z)
    (raw_one d ad h m z) (fun c _ => (post_unit d ad e j c).b z)
    ((post_unit d ad e j a).b z) (tower d ad e j h m z)

theorem block_error (ad : AD M) (e : M.mem X (ActualBorel M)) (j : N M) (h : Level k a)
    (m : Nat) (z : Real M) :
    M.sub (CutMul M (second d X j a z) (errorSum d X m a z)) (energy d X j m a z) := by
  have p := square_mem ((post_unit d ad e j a).r.cut z)
  have g : typedOn m a (fun c => squareChange M (law d X m a c z) (raw d m a c z)) :=
    fun _ _ => square_mem (separation_cut _ _)
  rw [errorSum,second,← tree_scale g p]
  exact tree_mono (fun c v => cutMul_mem p (g c v))
    (fun c v => cutMul_mem (raw_typed d ad h m z c v) (square_mem (separation_cut _ _)))
    (fun _ v => bayes_error d ad e j h v z)

end IU881.Freeze.Block
