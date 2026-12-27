import IU881FeatureFold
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

def lowBit (i a : N M) := ∃ b, b < pow i ∧ wave (S i) a = wave (S i) b
theorem lowBitD (h : Num A i) (v : Num A j) : D A (fun t => lowBit (i t) (j t)) := by
  apply D.exN
  let b := Num.norm (V.last A)
  exact (b.lt (dyadicV h.up)).and ((waveV h.s v).up.eq (waveV h.s.up b))

theorem period_above (h : n ≤ k) : wave n (pow k) = 1 := by
  apply D.ind (r:=fun k => n ≤ k → wave n (pow k) = 1) _ _ _ k h
  · let t := Num.norm (V.root M)
    exact ((Num.const n).le t).imp ((waveV (Num.const _) (dyadicV t)).eq (CV.const _))
  · rintro (rfl|p)
    · exact wave_period _
    exact (lt0 _ p).elim
  intro i ih p
  rcases p with rfl|p
  · exact wave_period _
  rw [pow_next,wave_add,ih (ltS.mp p),_root_.one_mul]

theorem bit_lower (h : n < k) (a : N M) : lowBit n (pow k +ₘ a) ↔ lowBit n a := by
  unfold lowBit
  rw [wave_add,period_above (Sle.mpr h),_root_.one_mul]

theorem bit_upper (h : a < pow k) : ¬ lowBit k (pow k +ₘ a) := by
  rintro ⟨b,p,t⟩
  have q := strictR (pow k) h
  rw [← pow_next] at q
  have e := wave_inj _ _ _ q (tll p (by rw [pow_next]; exact leP _ _)) t
  exact (ne_of_lt (tll p (leP (pow k) a))) e.symm

def factor (J K : N M → SR M) (a i : N M) :=
  if lowBit i a then J i else K i

def tensor (J K : N M → SR M) (k a : N M) := product k (factor J K a)

theorem factor_code (h : RC J) (g : RC K) (a : N M) : RC (factor J K a) :=
  fun _ _ _ t => SV.ite (lowBitD t (Num.const a)) (h t) (g t)
theorem tensorV {F G : Γ → N M → SR M} (u : Num A i) (v : Num A j)
    (p : SV A.up (fun a => F a.1 (asN M a.2))) (q : SV A.up (fun a => G a.1 (asN M a.2))) :
    SV A (fun t => tensor (F t) (G t) (i t) (j t)) :=
  productV (H:=fun t => factor (F t) (G t) (j t)) u
    (SV.ite (lowBitD (Num.norm (V.last A)) v.up) p q)
theorem tensor_code (h : RC J) (g : RC K) (k : N M) : RC (tensor J K k) :=
  fun _ _ _ t => tensorV (F:=fun _ => J) (G:=fun _ => K) (Num.const k) t
    (h (Num.norm (V.last _))) (g (Num.norm (V.last _)))

theorem tensor_left (h : RC J) (g : RC K) (v : a < pow k) :
    tensor J K (S k) a = tensor J K k a * J k := by
  unfold tensor
  rw [product_step (factor_code h g a),show factor J K a k = J k from ite_eq_left ⟨a,v,rfl⟩]

theorem tensor_right (h : RC J) (g : RC K) (v : a < pow k) :
    tensor J K (S k) (pow k +ₘ a) = tensor J K k a * K k := by
  unfold tensor
  rw [product_step (factor_code h g _),show factor J K (pow k +ₘ a) k = K k from ite_eq_right (bit_upper v)]
  apply congrArg (fun x => x * K k)
  apply product_congr (factor_code h g _) (factor_code h g _)
  intro i t; simp only [factor,bit_lower t]

def dot (n : N M) (J K : N M → SR M) := fold n (fun i => J i * K i)
def pairFactor (J K L₁ L₂ : N M → SR M) (i : N M) := J i * L₁ i + K i * L₂ i

theorem dot_tensor (h : RC J) (g : RC K) (x : RC L₁) (y : RC L₂) (k : N M) :
    dot (pow k) (tensor J K k) (tensor L₁ L₂ k) = product k (pairFactor J K L₁ L₂) := by
  have w : RC (pairFactor J K L₁ L₂) := (h.mul x).add (g.mul y)
  have a (k) := (tensor_code h g k).mul (tensor_code x y k)
  apply D.ind (r:=fun k => dot (pow k) (tensor J K k) (tensor L₁ L₂ k) =
    product k (pairFactor J K L₁ L₂)) _ _ _ k
  · let i := Num.norm (V.root M)
    let b := Num.norm (V.last (base M))
    apply SV.eq _ (w.productV i)
    apply foldV (dyadicV i)
    exact (tensorV (F:=fun _ => J) (G:=fun _ => K) i.up b
      (h (Num.norm (V.last _))) (g (Num.norm (V.last _)))).mul
      (tensorV (F:=fun _ => L₁) (G:=fun _ => L₂) i.up b
        (x (Num.norm (V.last _))) (y (Num.norm (V.last _))))
  · unfold dot
    rw [pow_zero,show (1 : N M) = S 0 from rfl,fold_succ (a 0),fold_zero (a 0)]
    simp only [tensor,product_zero]; grind only
  intro i ih
  unfold dot at ih ⊢
  let T := fun j => tensor J K (S i) j * tensor L₁ L₂ (S i) j
  let U := fun j => tensor J K i j * tensor L₁ L₂ i j
  have e : RC (fun j => T (pow i +ₘ j)) := fun _ _ _ u => a (S i) ((Num.const _).add u)
  have l : fold (pow i) T = fold (pow i) (fun j => (J i * L₁ i) * U j) := by
    apply fold_congr (a (S i)) ((RC.const _).mul (a i))
    intro j v; rw [tensor_left h g v,tensor_left x y v]; grind only
  have r : fold (pow i) (fun j => T (pow i +ₘ j)) = fold (pow i) (fun j => (K i * L₂ i) * U j) := by
    apply fold_congr e ((RC.const _).mul (a i))
    intro j v; unfold T; rw [tensor_right h g v,tensor_right x y v]; grind only
  rw [pow_next,fold_append (a (S i)),l,r,fold_scale (a i),fold_scale (a i),ih,product_step w]
  unfold pairFactor; grind only
end IU881.Freeze.Block.Fourier
