import IU881GridExchange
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

def basis : Nat → N M → N M → N M → FC M
  | 0,_,_,_ => 1
  | m+1,k,a,x => mode k (lo a) (lo x) * basis m k (hi a) (hi x)

theorem basis_cp (m : Nat) (k a b x y : N M) :
    basis (m+1) k (cp a b) (cp x y) = mode k a x * basis m k b y := by
  rw [basis,lo_cp,lo_cp,hi_cp,hi_cp]

theorem basis_matrix (m : Nat) (k : N M) : Matrix (basis m k) := by
  induction m with
  | zero => exact fun _ _ _ _ _ _ => CV.const _
  | succ m ih =>
    exact fun _ _ _ _ u v => ((mode_matrix _ ) u.lo v.lo).mul (ih u.hi v.hi)

theorem basis_unit (m : Nat) (k a x : N M) : sq (basis m k a x) = 1 := by
  induction m generalizing a x with
  | zero => exact sq_one _
  | succ m ih =>
    rw [basis,sq_mul,mode_unit,ih]; grind only

theorem basis_swap (m : Nat) (k a x : N M) : basis m k a x = basis m k x a := by
  induction m generalizing a x with
  | zero => rfl
  | succ m ih => rw [basis,basis,mode_swap,ih]

def volume : Nat → N M → SR M
  | 0,_ => 1
  | m+1,k => period k * volume m k
theorem volume_pos (m : Nat) (k : N M) : 0 < volume m k := by
  induction m with
  | zero => exact zero_lt_one
  | succ m ih => exact sr_positive _ _ (period_pos k) ih

theorem inc_mul (u v : SR M) : inc (u*v) = inc u * inc v := by
  apply FC.ext <;> simp only [inc,re_mul,im_mul] <;> grind only
theorem inc_add (u v : SR M) : inc (u+v) = inc u + inc v := by
  apply FC.ext <;> simp only [inc,re_add,im_add]; grind only
theorem inc_conj (u : SR M) : cnj (inc u) = inc u := by
  apply FC.ext <;> simp only [inc,cnj]; grind only

def gpair (m : Nat) (k a b i : N M) := basis m k a i * cnj (basis m k b i)
theorem gpairC (m : Nat) (k a b : N M) : Coded (gpair m k a b) :=
  ((basis_matrix m k).row a).mul ((basis_matrix m k).row b).conj

theorem gpair_step (m : Nat) (k a b u v i j : N M) :
    gpair (m+1) k (cp a u) (cp b v) (cp i j) =
    pairing k a b i * gpair m k u v j := by
  rw [gpair,basis_cp,basis_cp,cnj_mul,pairing,gpair]; grind only

theorem grid_orthogonal {b : N M} (p : grid m k a) (q : grid m k b) :
    gsum m k (gpair m k a b) = if a = b then inc (volume m k) else 0 := by
  induction m generalizing a b with
  | zero =>
    change a = 0 at p; change b = 0 at q
    subst a; subst b; rw [ite_eq_left rfl]
    exact unit_inverse (sq_one M)
  | succ m ih =>
    obtain ⟨x,u,rfl⟩ : ∃ x u, a = cp x u := ⟨_,_,p.1⟩
    obtain ⟨y,v,rfl⟩ : ∃ y v, b = cp y v := ⟨_,_,q.1⟩
    obtain ⟨s,t⟩ := grid_cp.mp p
    obtain ⟨w,z⟩ := grid_cp.mp q
    have e (i : N M) :
        gsum m k (fun j => gpair (m+1) k (cp x u) (cp y v) (cp i j)) =
          pairing k x y i * gsum m k (gpair m k u v) := by
      rw [funext (gpair_step m k x y u v i),gsum_mul _ (gpairC _ _ _ _)]
    rw [gsum,funext e,sum_right _ (pairingC k x y),orthogonality s w,ih t z,volume,inc_mul]
    by_cases r : x = y
    · subst y
      rw [ite_eq_left rfl]
      by_cases l : u = v
      · subst v; rw [ite_eq_left rfl,ite_eq_left rfl]
      rw [ite_eq_right l,ite_eq_right (fun g => l (cp_inj g).2)]; grind only
    rw [ite_eq_right r,ite_eq_right (fun g => r (cp_inj g).1)]; grind only

theorem grid_card (m : Nat) (k : N M) :
    gsum m k (fun _ => 1) = inc (volume m k) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [gsum,volume,inc_mul,period,← sum_ones (pow k),← sum_right _ (Coded.const 1)]
    apply congrArg (csum _); funext
    rw [ih]; grind only
end IU881.Freeze.Block.Fourier
