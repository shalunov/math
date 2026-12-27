import IU881MotionAgreement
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

variable {H₁ : N M → M.obj} {H₂ : N M → N M → M.obj}

theorem left_right (h : Level k a) (u : belowWord m (extend a 0) c)
    (v : belowWord m (extend a 1) c) : False := by
  have p := leaf_sub (child h (.inl rfl)) u
  have q := leaf_sub (child h (.inr rfl)) v
  obtain ⟨x,rfl⟩ := leaf_level (child h (.inl rfl)) u
  have y (i) : M.mem x.v (inputCell M (Cyl x i)) := (inputCell_spec _ _).mpr
    ⟨(M.power_spec _ _).mpr x.sub,by rw [view_eq]; exact own _ _⟩
  have e := p _ (y _)
  have f := q _ (y _)
  rw [inputCell_spec,view_eq,next_word h x (.inl rfl)] at e
  rw [inputCell_spec,view_eq,next_word h x (.inr rfl)] at f
  exact nz (f.2.2.trans e.2.2.symm)

theorem tree_zero (m : Nat) (a : N M) : treeSum m a (fun _ => M.empty) = M.empty := by
  induction m generalizing a with
  | zero => rfl
  | succ _ ih => rw [treeSum,ih,ih,cut_add_zero (numerical_zero M)]

theorem tree_single (h : Level k a) (v : belowWord m a c) (g : M.mem (H₁ c) (NumberCuts M))
    (u : ∀ j, belowWord m a j → j ≠ c → H₁ j = M.empty) : treeSum m a H₁ = H₁ c := by
  induction m generalizing a k with
  | zero => rw [treeSum,show c = a from v]
  | succ m ih =>
    rw [treeSum]
    rcases v with r|r
    · have e : treeSum m (extend a 1) H₁ = M.empty :=
        (tree_congr (L₂:=fun _ => M.empty) (fun j t => u j (.inr t)
          (fun w => left_right h r (w ▸ t)))).trans (tree_zero _ _)
      rw [ih (child h (.inl rfl)) r (fun j t => u j (.inl t)),e,cut_add_zero g]
    have e : treeSum m (extend a 0) H₁ = M.empty :=
      (tree_congr (L₂:=fun _ => M.empty) (fun j t => u j (.inl t)
        (fun w => left_right h (w ▸ t) r))).trans (tree_zero _ _)
    rw [ih (child h (.inr rfl)) r (fun j t => u j (.inr t)),e,cutAdd_comm (numerical_zero M) g,
      cut_add_zero g]

theorem transpose_tree {n : Nat} (g : ∀ i, belowWord m a i → typedOn n b (H₂ i)) :
    treeSum m a (fun i => treeSum n b (H₂ i)) =
      treeSum n b (fun j => treeSum m a (fun i => H₂ i j)) := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    have t : ∀ c, (∀ i, belowWord m c i → belowWord (m+1) a i) →
        typedOn n b (fun j => treeSum m c (fun i => H₂ i j)) :=
      fun _ v j u => tree_mem (fun i r => g i (v i r) j u)
    have p := t (extend a 0) (fun _ => Or.inl)
    have q := t (extend a 1) (fun _ => Or.inr)
    simp only [treeSum]
    rw [ih (a:=extend a 0) (fun i r => g i (.inl r)),ih (a:=extend a 1) (fun i r => g i (.inr r)),
      tree_add p q]

variable (T₁ : Motion l m)

theorem Motion.sum (h : Level (start l m k) a) (g : typedOn m (T₁.image a) H₁) :
    treeSum m a (fun c => H₁ (T₁.image c)) = treeSum m (T₁.image a) H₁ := by
  let Z := fun i j => if j = T₁.image i then H₁ j else M.empty
  obtain ⟨p,q⟩ := T₁.permutation h
  have t : ∀ i, belowWord m a i → typedOn m (T₁.image a) (Z i) := by
    intro i _ j v
    unfold Z
    split
    · exact g j v
    exact numerical_zero M
  refine Eq.trans ?_ ((transpose_tree t).trans ?_)
  · apply tree_congr
    intro i v
    have r : Z i (T₁.image i) = H₁ (T₁.image i) := ite_eq_left rfl
    exact (r.symm.trans (tree_single (T₁.mapsLevel h) (p i v).1
      (H₁:=Z i) (r.symm ▸ g _ (p i v).1) (fun _ _ ne => ite_eq_right ne)).symm)
  apply tree_congr
  intro j v
  have r : Z (T₁.inv.image j) j = H₁ j := ite_eq_left (q j v).2.symm
  refine (tree_single h (q j v).1 (H₁:=fun i => Z i j) (r.symm ▸ g j v) ?_).trans r
  intro i u ne
  exact ite_eq_right (fun e => ne ((p i u).2.symm.trans (congrArg T₁.inv.image e.symm)))

end IU881.Freeze.Block
