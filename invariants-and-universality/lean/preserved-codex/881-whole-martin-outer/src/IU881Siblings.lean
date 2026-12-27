import IU881ExpectedPayment
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block.Fourier
open IU862.Native.Arithmetic hiding add_assoc mul_add mul_zero mul_comm mul_assoc
open IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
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
open IU821FO (pow pow_pos stretch stretchD stretch_zero stretch_s)
local infixl:70 " *ₘ " => IU862.Native.Arithmetic.times
local infixl:65 " +ₘ " => plus
open IU821FO (Level extend InCyl Cyl cyl_eq own)
variable {β r s : Nat} {u v : N M}
open IU821FO (cylD)
open IU821FO (agreeCyl unword unword_cyl)
variable {objs : N M → M.obj} {meas : M.obj → M.obj}
variable {Φ : N M → Real M → M.obj}
variable {s₁ s₂ s₃ s₄ δ ε : SR M} {Ψ : N M → Real M → M.obj}
variable {J K L₁ L₂ : N M → SR M}
variable {r₁ r₂ : SR M}
variable {Z₁ Z₂ : N M → Real M → M.obj}
variable {R₁ : N M → N M → Real M → M.obj}

def offsetTag (l : N M) (m : Nat) (n c b : N M) :=
  Cyl (tape (fun i => bx (symbol l m n c i) (symbol l m n b i))) (width M m)

theorem offset_diff (l : N M) (m : Nat) (n c b : N M) :
    difference l m n c b (offsetTag l m n c b) := by
  have h : FnV (base M) (fun _ i => bx (symbol l m n c i) (symbol l m n b i)) := by
    have j := (Num.const (start l m n)).add (Num.norm (V.last (base M)))
    exact ((Num.const c).look j).bx ((Num.const b).look j)
  intro i u
  rw [offsetTag,Cyl,look_tab (bitIn _) u,(h.internal M.empty).bit_tape,bx_normal]

theorem neighbor_offset (x : Real M) (h : belowWord m (Cyl x (start l m n)) b) :
    b = neighbor l m (offsetTag l m n (Cyl x (start l m (S n))) b) n x :=
  neighbor_unique x h (offset_diff _ _ _ _ _)

theorem offset_neighbor (x : Real M) (h : Level (width M m) v) :
    offsetTag l m n (Cyl x (start l m (S n))) (neighbor l m v n x) = v := by
  apply vector_eq ⟨_,rfl⟩ h
  intro i u
  exact (offset_diff _ _ _ _ _ i u).symm.trans (neighbor_difference l n x h i u)

theorem offset_star (x : Real M) (h : belowWord m (Cyl x (start l m n)) b) :
    star (width M m) (offsetTag l m n (Cyl x (start l m (S n))) b) ↔
      b ≠ Cyl x (start l m (S n)) := by
  constructor
  · rintro ⟨_,i,t,q⟩ rfl
    rw [← offset_diff _ _ _ _ _ i t] at q
    rcases symbol_valid x h t with r|r <;> simp [r,bx,nz,nz.symm] at q
  intro y
  refine ⟨⟨_,rfl⟩,?_⟩
  by_contra e
  have f : difference l m n (Cyl x (start l m (S n))) (Cyl x (start l m (S n)))
      (offsetTag l m n (Cyl x (start l m (S n))) b) := by
    intro i t
    rcases vector_bit (u:=offsetTag l m n (Cyl x (start l m (S n))) b) ⟨_,rfl⟩ t with j|j
    · rcases symbol_valid x (actual_child l m n x) t with r|r <;> simp [j,r,bx,nz]
    exact (e ⟨i,t,j⟩).elim
  exact y ((neighbor_offset x h).trans (neighbor_unique x (actual_child _ _ _ x) f).symm)

variable {A₁ : N M → M.obj}

def rest (m : Nat) (a c : N M) (J : N M → M.obj) :=
  treeSum m a (fun b => if b ≠ c then J b else M.empty)

theorem rest_cut (h : typedOn m a A₁) (c : N M) : M.mem (rest m a c A₁) (NumberCuts M) := by
  apply tree_mem
  intro b hb
  by_cases u : b = c
  · simp only [u,ne_eq,not_true_eq_false,ite_false]; exact numerical_zero M
  simp only [ne_eq,u,not_false_eq_true,ite_true]; exact h b hb

theorem rest_sum (e : Level k a) (h : typedOn m a A₁) (g : belowWord m a c) :
    CutAdd M (A₁ c) (rest m a c A₁) = treeSum m a A₁ := by
  let D := fun b => if b = c then A₁ c else M.empty
  let E := fun b => if b ≠ c then A₁ b else M.empty
  have f : typedOn m a D := by
    intro b _
    unfold D
    split
    · exact h c g
    exact numerical_zero M
  have t : typedOn m a E := by
    intro b v
    unfold E
    split
    · exact h b v
    exact numerical_zero M
  have q : treeSum m a D = A₁ c := (tree_single e g (f c g)
    (fun _ _ w => ite_eq_right w)).trans (ite_eq_left rfl)
  change CutAdd M _ (treeSum m a E) = _
  rw [← q,← tree_add f t]
  apply tree_congr
  intro b v
  by_cases w : b = c
  · subst b
    exact (show CutAdd M (D c) (E c) = A₁ c by
      simp only [D,E,ite_true,ne_eq,not_true_eq_false,ite_false,cut_add_zero (h c g)])
  simp only [D,E,w,ite_false,ne_eq,not_false_eq_true,ite_true,cutAdd_comm (numerical_zero M) (h b v),
    cut_add_zero (h b v)]
end IU881.Freeze.Block.Fourier
