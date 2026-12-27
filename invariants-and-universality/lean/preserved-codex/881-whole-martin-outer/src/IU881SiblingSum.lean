import IU881Siblings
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

variable {A₁ : N M → M.obj}

theorem sibling_sum (x : Real M) (t : typedOn m (Cyl x (start l m n)) A₁) :
    starSum m (fun v => A₁ (neighbor l m v n x)) =
      rest m (Cyl x (start l m n)) (Cyl x (start l m (S n))) A₁ := by
  let c := Cyl x (start l m (S n))
  let a := Cyl x (start l m n)
  let D := fun b => if b ≠ c then A₁ b else M.empty
  let W := fun v b => if v = offsetTag l m n c b then D b else M.empty
  have h : Level (start l m n) a := ⟨x,rfl⟩
  have g : typedOn m a D := by
    intro b u
    unfold D
    split
    · exact t _ u
    exact numerical_zero M
  have p : ∀ v, belowWord m (emptyWord M) v → typedOn m a (W v) := by
    intro v _ b u
    unfold W
    split
    · exact g _ u
    exact numerical_zero M
  refine Eq.trans ?_ ((transpose_tree p).trans ?_)
  · apply tree_congr
    intro v u
    have r := (first_child m v).mp u
    have o := offset_neighbor (l:=l) (n:=n) x r
    have q := neighbor_child l m v n x
    have e := offset_star x q
    rw [o] at e
    have f := tree_single h q (p v u _ q) (fun b t' y => ite_eq_right (fun eq =>
      y ((neighbor_offset x t').trans (congrArg (fun j => neighbor l m j n x) eq.symm))))
    rw [f]
    change (if star (width M m) v then _ else _) = (if v = _ then D _ else _)
    rw [ite_eq_left o.symm,e]
    by_cases t : neighbor l m v n x = Cyl x (start l m (S n)) <;> simp [D,c,t]
  apply tree_congr
  intro b u
  have j := (first_child m (offsetTag l m n c b)).mpr ⟨_,rfl⟩
  exact (tree_single (empty_start m) j (H₁:=fun v => W v b) (p _ j _ u)
    (fun _ _ w => ite_eq_right w)).trans (ite_eq_left rfl)

theorem swap_rest {A₂ : N M → M.obj} (p : typedOn m a A₁) (q : typedOn m a A₂) :
    treeSum m a (fun c => CutMul M (A₁ c) (rest m a c A₂)) =
    treeSum m a (fun b => CutMul M (rest m a b A₁) (A₂ b)) := by
  let W := fun c b => if b ≠ c then CutMul M (A₁ c) (A₂ b) else M.empty
  have h : ∀ c, belowWord m a c → typedOn m a (W c) := by
    intro c v b u
    unfold W
    split
    · exact cutMul_mem (p c v) (q b u)
    exact numerical_zero M
  refine Eq.trans ?_ ((transpose_tree h).trans ?_)
  · apply tree_congr
    intro c v
    have u : typedOn m a (fun b => if b ≠ c then A₂ b else M.empty) := by
      intro b t
      by_cases y : b = c
      · subst b; simp only [ne_eq,not_true_eq_false,ite_false]; exact numerical_zero M
      simp only [ne_eq,y,not_false_eq_true,ite_true]; exact q b t
    refine (tree_scale u (p c v)).symm.trans ?_
    apply tree_congr
    intro b _
    by_cases y : b = c <;> simp [W,y,cut_mul_zero (p c v)]
  apply tree_congr
  intro b u
  have v : typedOn m a (fun c => if c ≠ b then A₁ c else M.empty) := by
    intro c t
    by_cases y : c = b
    · subst c; simp only [ne_eq,not_true_eq_false,ite_false]; exact numerical_zero M
    simp only [ne_eq,y,not_false_eq_true,ite_true]; exact p c t
  refine Eq.trans ?_ (tree_right v (q b u))
  apply tree_congr
  intro c _
  by_cases y : b = c
  · subst c
    simp only [W,ne_eq,not_true_eq_false,ite_false,cutMul_comm (numerical_zero M) (q b u),cut_mul_zero (q b u)]
  simp [W,y,Ne.symm y]

theorem swap_star {A₂ : N M → N M → M.obj}
    (p : ∀ v, star (width M m) v → typedOn m a (A₂ v)) :
    starSum m (fun v => treeSum m a (A₂ v)) =
      treeSum m a (fun c => starSum m (fun v => A₂ v c)) := by
  let f := fun v c => if star (width M m) v then A₂ v c else M.empty
  have h : ∀ v, belowWord m (emptyWord M) v → typedOn m a (f v) := by
    intro v _ c u
    unfold f
    split
    · exact p _ ‹_› _ u
    exact numerical_zero M
  refine Eq.trans ?_ (transpose_tree h)
  apply tree_congr
  intro v _
  by_cases e : star (width M m) v
  · simp only [e,ite_true]
  simp only [e,ite_false,tree_zero]
end IU881.Freeze.Block.Fourier
