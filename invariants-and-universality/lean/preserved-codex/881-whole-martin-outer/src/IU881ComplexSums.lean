import IU881TranslationGap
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

def Coded (F : N M → FC M) :=
  ∀ ⦃Γ : Type u⦄ ⦃A : Ctx M Γ⦄ ⦃i : Γ → N M⦄, Num A i → CV A (fun t => F (i t))

def csum (n : N M) (F : N M → FC M) : FC M :=
  asFC M (pick M.empty fun y => ∃ T, (∀ i, entry M T i = F i) ∧
    y = (runAt (fun T i v => v + entry M T i) T 0 n).code)

theorem sumUpdate (M : Model.{u}) : Update M (fun T i v => v + entry M T i) :=
  fun h u v => v.add (entryV h u)

theorem csumV {J : Γ → N M → FC M} (u : Num A i)
    (v : CV A.up (fun t => J t.1 (asN M t.2))) :
    CV A (fun t => csum (i t) (J t)) := by
  unfold csum
  apply asFC_V
  apply V.pick (V.const _)
  apply D.ex
  apply D.and
  · apply D.allN
    apply CV.eq (entryV (V.last _).up (Num.norm (V.last _)))
    apply V.pull (B:=A.up.up.up) (r:=fun t => (t.1.1.1,t.2)) v
    intro t h
    rcases h with rfl|⟨w,a,rfl⟩
    · exact .inl rfl
    exact .inr ⟨_,.inr ⟨_,.inr ⟨w,a,rfl⟩,rfl⟩,rfl⟩
  exact (V.last A).up.eq (runV (sumUpdate M) (V.last _) (CV.const _) u.up.up)

variable {J K : N M → FC M}

theorem Coded.base (h : Coded J) : CV (IU823FO.base M) (fun t => J (asN M t)) :=
  h (Num.norm (V.root M))
theorem Coded.sum (h : Coded J) (u : Num A i) : CV A (fun a => csum (i a) J) :=
  csumV u (h (Num.norm (V.last _)))
theorem Coded.const (z : FC M) : Coded (fun _ => z) := fun _ _ _ _ => CV.const _
theorem Coded.add (h : Coded J) (g : Coded K) : Coded (fun i => J i + K i) :=
  fun _ _ _ u => (h u).add (g u)
theorem Coded.mul (h : Coded J) (g : Coded K) : Coded (fun i => J i * K i) :=
  fun _ _ _ u => (h u).mul (g u)
theorem Coded.sub (h : Coded J) (g : Coded K) : Coded (fun i => J i - K i) :=
  fun _ _ _ u => (h u).sub (g u)
theorem Coded.conj (h : Coded J) : Coded (fun i => cnj (J i)) := fun _ _ _ u => (h u).conj

theorem csum_eval (h : ∀ i, entry M T i = J i) (n : N M) :
    csum n J = runAt (fun U i v => v + entry M U i) T 0 n := by
  let b := fun U => runAt (fun U i v => v + entry M U i) U 0 n
  have e : pick M.empty (fun y => ∃ U, (∀ i, entry M U i = J i) ∧ y = (b U).code) =
      (b T).code := by
    apply pick_spec ⟨T,h,rfl⟩
    rintro _ ⟨U,g,rfl⟩
    apply congrArg FC.code
    unfold b
    apply D.ind (r:=fun k => runAt (fun U i v => v + entry M U i) U 0 k =
      runAt (fun U i v => v + entry M U i) T 0 k) _ _ _ n
    · let i := Num.norm (V.root M)
      exact (runV (sumUpdate M) (V.const _) (CV.const _) i).eq
        (runV (sumUpdate M) (V.const _) (CV.const _) i)
    · rw [run_zero (sumUpdate M),run_zero (sumUpdate M)]
    intro i ih
    rw [run_next (sumUpdate M),run_next (sumUpdate M),g,h,ih]
  unfold csum
  rw [e,asFC_code]

theorem sum_zero (h : Coded J) : csum 0 J = 0 := by
  obtain ⟨T,g⟩ := fc_table h.base
  rw [csum_eval g,run_zero (sumUpdate M)]

theorem sum_step (h : Coded J) (k : N M) : csum (S k) J = csum k J + J k := by
  obtain ⟨T,g⟩ := fc_table h.base
  rw [csum_eval g,csum_eval g,run_next (sumUpdate M),g]

theorem sum_congr (h : Coded J) (g : Coded K) (p : ∀ i, i < n → J i = K i) :
    csum n J = csum n K := by
  apply D.ind (r:=fun k => (∀ i, i < k → J i = K i) → csum k J = csum k K) _ _ _ n p
  · let i := Num.norm (V.root M)
    let j := Num.norm (V.last (base M))
    exact (D.allN ((j.lt i.up).imp ((h j).eq (g j)))).imp ((h.sum i).eq (g.sum i))
  · intro _; rw [sum_zero h,sum_zero g]
  intro i ih v
  rw [sum_step h,sum_step g,v _ (next _),ih (fun j l => v _ (trans l (next _)))]

theorem sum_add (h : Coded J) (g : Coded K) (n : N M) :
    csum n (fun i => J i + K i) = csum n J + csum n K := by
  apply D.ind (r:=fun k => csum k (fun i => J i + K i) = csum k J + csum k K) _ _ _ n
  · let i := Num.norm (V.root M)
    exact ((h.add g).sum i).eq ((h.sum i).add (g.sum i))
  · rw [sum_zero (h.add g),sum_zero h,sum_zero g]; grind only
  intro i ih
  rw [sum_step (h.add g),sum_step h,sum_step g,ih]; grind only

theorem sum_mul (z : FC M) (h : Coded J) (n : N M) :
    csum n (fun i => z * J i) = z * csum n J := by
  have t := (Coded.const z).mul h
  apply D.ind (r:=fun k => csum k (fun i => z * J i) = z * csum k J) _ _ _ n
  · let i := Num.norm (V.root M)
    exact (t.sum i).eq ((CV.const _).mul (h.sum i))
  · rw [sum_zero t,sum_zero h]; grind only
  intro i ih
  rw [sum_step t,sum_step h,ih]; grind only

theorem sum_cnj (h : Coded J) (n : N M) :
    csum n (fun i => cnj (J i)) = cnj (csum n J) := by
  apply D.ind (r:=fun k => csum k (fun i => cnj (J i)) = cnj (csum k J)) _ _ _ n
  · let i := Num.norm (V.root M)
    exact (h.conj.sum i).eq (h.sum i).conj
  · rw [sum_zero h.conj,sum_zero h]
    apply FC.ext <;> simp only [cnj,re_zero,im_zero]; grind only
  intro i ih
  rw [sum_step h.conj,sum_step h,ih,cnj_add]
end IU881.Freeze.Block.Fourier
