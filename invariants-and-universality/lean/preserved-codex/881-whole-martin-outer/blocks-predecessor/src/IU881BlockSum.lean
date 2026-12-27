import IU881BlockLeaves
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

def treeSum : Nat → N M → (N M → M.obj) → M.obj
  | 0,a,F => F a
  | m+1,a,F => CutAdd M (treeSum m (extend a 0) F) (treeSum m (extend a 1) F)

def typedOn (m : Nat) (a : N M) (F : N M → M.obj) :=
  ∀ c, belowWord m a c → M.mem (F c) (NumberCuts M)

variable {J L₁ L₂ : N M → M.obj}

theorem typedOn.left (v : typedOn (m+1) a J) : typedOn m (extend a 0) J :=
  fun _ h => v _ (.inl h)

theorem typedOn.right (v : typedOn (m+1) a J) : typedOn m (extend a 1) J :=
  fun _ h => v _ (.inr h)

theorem tree_mem (v : typedOn m a J) : M.mem (treeSum m a J) (NumberCuts M) := by
  induction m generalizing a with
  | zero => exact v _ rfl
  | succ _ ih => exact cutAdd_mem (ih v.left) (ih v.right)

theorem tree_congr (e : ∀ c, belowWord m a c → L₁ c = L₂ c) :
    treeSum m a L₁ = treeSum m a L₂ := by
  induction m generalizing a with
  | zero => exact e _ rfl
  | succ _ ih =>
    exact congrArg₂ (CutAdd M) (ih (a:=extend a 0) (fun c h => e c (.inl h)))
      (ih (a:=extend a 1) (fun c h => e c (.inr h)))

theorem tree_mono (u : typedOn m a L₁) (v : typedOn m a L₂)
    (e : ∀ c, belowWord m a c → M.sub (L₁ c) (L₂ c)) :
    M.sub (treeSum m a L₁) (treeSum m a L₂) := by
  induction m generalizing a with
  | zero => exact e _ rfl
  | succ _ ih =>
    exact cut_add_mono (tree_mem u.left) (tree_mem u.right)
      (tree_mem v.left) (tree_mem v.right) (ih u.left v.left (fun c h => e c (.inl h)))
      (ih u.right v.right (fun c h => e c (.inr h)))

theorem tree_add (u : typedOn m a L₁) (v : typedOn m a L₂) :
    treeSum m a (fun c => CutAdd M (L₁ c) (L₂ c)) =
      CutAdd M (treeSum m a L₁) (treeSum m a L₂) := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [treeSum,ih u.left v.left,ih u.right v.right,treeSum,treeSum]
    exact cut_add_rotate_four (tree_mem u.left) (tree_mem v.left) (tree_mem u.right) (tree_mem v.right)

theorem tree_scale (u : typedOn m a J) (v : M.mem X (NumberCuts M)) :
    treeSum m a (fun c => CutMul M X (J c)) = CutMul M X (treeSum m a J) := by
  induction m generalizing a with
  | zero => rfl
  | succ _ ih =>
    rw [treeSum,ih u.left,ih u.right,treeSum,cut_left_distrib v (tree_mem u.left) (tree_mem u.right)]

theorem tree_right (u : typedOn m a J) (v : M.mem X (NumberCuts M)) :
    treeSum m a (fun c => CutMul M (J c) X) = CutMul M (treeSum m a J) X := by
  induction m generalizing a with
  | zero => rfl
  | succ _ ih =>
    rw [treeSum,ih u.left,ih u.right,treeSum,mulSum (tree_mem u.left) (tree_mem u.right) v]

theorem treeV (m : Nat) (a : Num A i) {K : Γ → N M → M.obj}
    (v : ∀ {j : Γ → N M}, Num A j → V A (fun t => K t (j t))) :
    V A (fun t => treeSum m (i t) (K t)) := by
  induction m generalizing i with
  | zero => exact v a
  | succ _ ih => exact vCutOp false (ih (appendD a (Num.const 0))) (ih (appendD a (Num.const 1)))

theorem tree_rails {J : N M → Real M → M.obj} (u : ∀ c, belowWord m a c → CutRails M (J c)) :
    CutRails M (fun z => treeSum m a (fun c => J c z)) := by
  induction m generalizing a with
  | zero => exact u _ rfl
  | succ _ ih =>
    exact (ih (a:=extend a 0) (fun c h => u c (.inl h))).add
      (ih (a:=extend a 1) (fun c h => u c (.inr h)))

theorem tree_level {J : M.obj → M.obj} (l : FiniteAdd M J)
    (t : M.mem X (ActualBorel M)) (h : Level k a) (m : Nat) :
    treeSum m a (fun c => J (marked M c X)) = J (marked M a X) := by
  induction m generalizing k a with
  | zero => rfl
  | succ _ ih => rw [treeSum,ih (child h (.inl rfl)),ih (child h (.inr rfl)),← additive_marked_fork l t h]

theorem tree_uniform (a : N M) (m : Nat) (l : N M) :
    treeSum m a (fun _ => mesh (plus l (width M m))) = mesh l := by
  induction m generalizing a l with
  | zero => rw [treeSum,width,p0]
  | succ m ih => rw [treeSum,depth_s,ih,ih,mesh_half]

theorem tree_one (a : N M) (m : Nat) :
    treeSum m a (fun _ => mesh (width M m)) = CutOne M := by
  have v := tree_uniform a m 0
  have q := grid_top (M:=M) 0
  rw [pow,stretch_zero] at q
  rw [zp] at v
  exact v.trans ((grid_next 0 0).symm.trans q)

theorem mesh_unit (k : N M) : M.sub (mesh k) (CutOne M) := by
  have q := grid_le_one k (Sle.mpr (pow_pos k))
  rw [grid_next] at q
  exact q

end IU881.Freeze.Block
