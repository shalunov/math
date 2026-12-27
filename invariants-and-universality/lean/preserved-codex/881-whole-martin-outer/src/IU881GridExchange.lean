import IU881GridSum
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

variable {J K : N M → FC M} {U₁ : N M → N M → FC M} {d₁ : Nat}

theorem mixed_swap (h : Matrix U₁) (m : Nat) (k n : N M) :
    gsum m k (fun i => csum n (U₁ i)) =
      csum n (fun j => gsum m k (fun i => U₁ i j)) := by
  induction m generalizing U₁ with
  | zero => rfl
  | succ m ih =>
    have b (a : N M) : Matrix (fun i j => U₁ (cp a i) j) :=
      fun _ _ _ _ u v => h ((Num.const _).cp u) v
    let W := fun a j => gsum m k (fun i => U₁ (cp a i) j)
    have g : Matrix W := fun _ _ _ _ u v =>
      gsumV m (Num.const _) (h (u.up.cp (Num.norm (V.last _))) v.up)
    rw [gsum,← show csum (pow k) (fun a => csum n (W a)) =
      csum n (fun j => gsum (m+1) k (fun i => U₁ i j)) from exchange g _ _]
    exact congrArg (csum _) (funext fun i => ih (b i))

theorem grid_swap (h : Matrix U₁) (d₁ m : Nat) (k n : N M) :
    gsum d₁ k (fun i => gsum m n (U₁ i)) =
      gsum m n (fun j => gsum d₁ k (fun i => U₁ i j)) := by
  induction m generalizing U₁ with
  | zero => rfl
  | succ m ih =>
    have b (a : N M) : Matrix (fun i j => U₁ i (cp a j)) :=
      fun _ _ _ _ u v => h u ((Num.const _).cp v)
    let W := fun i a => gsum m n (fun j => U₁ i (cp a j))
    have g : Matrix W := fun _ _ _ _ u v =>
      gsumV m (Num.const _) (h u.up (v.up.cp (Num.norm (V.last _))))
    change gsum d₁ k (fun i => csum (pow n) (W i)) = _
    rw [mixed_swap g,gsum]
    exact congrArg (csum _) (funext fun i => ih (b i))

theorem grid_spike (z : FC M) (e : grid m k a) :
    gsum m k (fun i => if i = a then z else 0) = z := by
  induction m generalizing a with
  | zero =>
    change a = 0 at e; subst a
    exact ite_eq_left rfl
  | succ m ih =>
    obtain ⟨u,v,rfl⟩ : ∃ u v, a = cp u v := ⟨_,_,e.1⟩
    obtain ⟨p,q⟩ := grid_cp.mp e
    have t (i : N M) : gsum m k (fun j => if cp i j = cp u v then z else 0) =
        if i = u then z else 0 := by
      by_cases h : i = u
      · subst i
        rw [ite_eq_left rfl, show (fun j => if cp u j = cp u v then z else 0) =
          (fun j => if j = v then z else 0) from funext fun j =>
            if_congr ⟨fun w => (cp_inj w).2,fun w => congrArg (cp _) w⟩ rfl rfl]
        exact ih q
      rw [ite_eq_right h,show (fun j => if cp i j = cp u v then z else 0) =
        (fun _ => 0) from funext fun _ => ite_eq_right fun w => h (cp_inj w).1]
      exact gsum_nil _ _
    rw [gsum,funext t,spike,ite_eq_left p]

def Numeric (f : N M → N M) :=
  ∀ ⦃Γ : Type u⦄ ⦃A : Ctx M Γ⦄ ⦃i : Γ → N M⦄, Num A i → Num A (fun t => f (i t))

structure GPerm (m : Nat) (k : N M) where
  run : N M → N M
  back : N M → N M
  fr : Numeric run
  br : Numeric back
  fwd : ∀ x, grid m k x → grid m k (run x)
  bwd : ∀ x, grid m k x → grid m k (back x)
  left : ∀ x, grid m k x → back (run x) = x
  right : ∀ x, grid m k x → run (back x) = x

theorem Coded.comp {s : N M → N M} (h : Coded J) (r : Numeric s) :
    Coded (fun i => J (s i)) := fun _ _ _ u => h (r u)

theorem reindex (p : GPerm m k) (h : Coded J) :
    gsum m k (fun i => J (p.run i)) = gsum m k J := by
  let U := fun i j => if j = p.run i then J j else 0
  have c : Matrix U := fun _ _ _ _ u v => CV.ite (v.eq (p.fr u)) (h v) (CV.const _)
  refine (gsum_congr (h.comp p.fr) (c.gridRows m k) ?_).trans
    ((grid_swap c m m k k).trans (gsum_congr (c.gridCols m k) h ?_))
  · intro i t
    have g : U i = (fun j => if j = p.run i then J (p.run i) else 0) := by
      funext j; unfold U
      by_cases u : j = p.run i
      · rw [u]
      rw [ite_eq_right u,ite_eq_right u]
    rw [g,grid_spike _ (p.fwd _ t)]
  intro j t
  have v : Coded (fun i => if i = p.back j then J j else 0) :=
    fun _ _ _ u => CV.ite (u.eq (Num.const _)) (CV.const _) (CV.const _)
  refine (gsum_congr (c.col j) v ?_).trans (grid_spike _ (p.bwd _ t))
  intro i s; unfold U
  apply if_congr _ rfl rfl
  exact ⟨fun w => (p.left _ s).symm.trans (congrArg p.back w.symm),
    fun w => (p.right _ t).symm.trans (congrArg p.run w.symm)⟩
end IU881.Freeze.Block.Fourier
