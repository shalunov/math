import IU881FourierInversion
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

variable {J K : N M → FC M} {U₁ : N M → N M → FC M}

def grid : Nat → N M → N M → Prop
  | 0,_,x => x = 0
  | m+1,k,x => x = cp (lo x) (hi x) ∧ lo x < pow k ∧ grid m k (hi x)

theorem grid_cp {u v : N M} : grid (m+1) k (cp u v) ↔ u < pow k ∧ grid m k v := by
  rw [grid,lo_cp,hi_cp,and_iff_right rfl]
theorem gridD (m : Nat) (s : Num A i) (u : Num A j) : D A (fun t => grid m (i t) (j t)) := by
  induction m generalizing j with
  | zero => exact u.eq (Num.const _)
  | succ m ih =>
    exact (u.eq (u.lo.cp u.hi)).and ((u.lo.lt (dyadicV s)).and (ih u.hi))

def gsum : Nat → N M → (N M → FC M) → FC M
  | 0,_,J => J 0
  | m+1,k,J => csum (pow k) fun i => gsum m k (fun j => J (cp i j))

theorem gsumV {J : Γ → N M → FC M} (m : Nat) (u : Num A i)
    (v : CV A.up (fun t => J t.1 (asN M t.2))) :
    CV A (fun t => gsum m (i t) (J t)) := by
  induction m generalizing Γ with
  | zero =>
    have z := V.pull (B:=A) (r:=fun a => (a,(0 : N M).v)) v (by
      intro f h; rcases h with rfl|⟨_,p,rfl⟩
      · exact A.param _
      exact p)
    change CV A (fun t => J t (asN M (0 : N M).v)) at z
    rw [asN_v] at z
    exact z
  | succ m ih =>
    simp only [gsum]
    apply csumV (dyadicV u)
    apply ih u.up
    let e := (Num.norm (V.last A)).up.cp (Num.norm (V.last A.up))
    have w : CV A.up.up (fun a => J a.1.1 (cp (asN M a.1.2) (asN M a.2))) := by
      have h : D A.up.up.up (fun a => ∃ z, z = (cp (asN M a.1.1.2) (asN M a.1.2)).v ∧
          a.2 = (J a.1.1.1 (asN M z)).code) := by
        apply D.ex
        apply D.and ((V.last _).eq e.v.up.up)
        unfold CV V at v
        apply D.pull (B:=A.up.up.up.up) (r:=fun a => ((a.1.1.1.1,a.2),a.1.2)) v
        intro f g
        rcases g with rfl|⟨_,rfl|⟨q,p,rfl⟩,rfl⟩
        · exact .inr ⟨_,.inl rfl,rfl⟩
        · exact .inl rfl
        exact .inr ⟨_,.inr ⟨_,.inr ⟨_,.inr ⟨_,p,rfl⟩,rfl⟩,rfl⟩,rfl⟩
      unfold CV V
      exact h.congr fun a => by simp only [exists_eq_left,asN_v]
    exact w

theorem Coded.pre (h : Coded J) (a : N M) : Coded (fun i => J (cp a i)) :=
  fun _ _ _ u => h ((Num.const _).cp u)
theorem Coded.fibers (h : Coded J) (m : Nat) (k : N M) :
    Coded (fun i => gsum m k (fun j => J (cp i j))) :=
  fun _ _ _ u => gsumV m (Num.const _) (h (u.up.cp (Num.norm (V.last _))))
theorem Matrix.gridRows (h : Matrix U₁) (m : Nat) (k : N M) :
    Coded (fun i => gsum m k (U₁ i)) :=
  fun _ _ _ u => gsumV m (Num.const _) (h u.up (Num.norm (V.last _)))
theorem Matrix.gridCols (h : Matrix U₁) (m : Nat) (k : N M) :
    Coded (fun i => gsum m k (fun j => U₁ j i)) :=
  fun _ _ _ u => gsumV m (Num.const _) (h (Num.norm (V.last _)) u.up)

theorem gsum_congr (h : Coded J) (g : Coded K) (p : ∀ i, grid m k i → J i = K i) :
    gsum m k J = gsum m k K := by
  induction m generalizing J K with
  | zero => exact p _ rfl
  | succ m ih =>
    apply sum_congr (h.fibers m k) (g.fibers m k)
    exact fun i l => ih (h.pre i) (g.pre i) fun j y => p _ (grid_cp.mpr ⟨l,y⟩)

theorem gsum_mul (z : FC M) (h : Coded J) (m : Nat) (k : N M) :
    gsum m k (fun i => z * J i) = z * gsum m k J := by
  induction m generalizing J with
  | zero => rfl
  | succ m ih =>
    rw [gsum,gsum,← sum_mul z (h.fibers m k)]
    exact congrArg (csum _) (funext fun i => ih (h.pre i))

theorem gsum_right (z : FC M) (h : Coded J) (m : Nat) (k : N M) :
    gsum m k (fun i => J i * z) = gsum m k J * z := by
  rw [show (fun i => J i * z) = (fun i => z * J i) from funext fun i => mul_comm _ _,
    gsum_mul z h, mul_comm]

theorem gsum_cnj (h : Coded J) (m : Nat) (k : N M) :
    gsum m k (fun i => cnj (J i)) = cnj (gsum m k J) := by
  induction m generalizing J with
  | zero => rfl
  | succ m ih =>
    rw [gsum,gsum,← sum_cnj (h.fibers m k)]
    exact congrArg (csum _) (funext fun i => ih (h.pre i))

theorem gsum_add (h : Coded J) (g : Coded K) (m : Nat) (k : N M) :
    gsum m k (fun i => J i + K i) = gsum m k J + gsum m k K := by
  induction m generalizing J K with
  | zero => rfl
  | succ m ih =>
    rw [gsum,gsum,gsum,← sum_add (h.fibers m k) (g.fibers m k)]
    exact congrArg (csum _) (funext fun i => ih (h.pre i) (g.pre i))

theorem gsum_nil (m : Nat) (k : N M) : gsum m k (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [gsum,ih,sum_nil]
end IU881.Freeze.Block.Fourier
