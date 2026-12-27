import IU881NoSafeFiber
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

variable {S₁ : N M → M.obj}

theorem eventual_series (u : series J) (b : RC K) (a : N M)
    (t : ∀ i, a ≤ i → K i = J i) (h : ∀ i, 0 ≤ K i) (q : ∀ i, 0 ≤ J i) : series K := by
  obtain ⟨c,v,p⟩ := u
  have l := (fold_nonnegative c (n:=a) (fun j _ => q j))
  have w := l.trans (p a)
  refine ⟨b,fold a K + v,fun i => ?_⟩
  rcases split_sum a (S i) i (tll (next _) (leQ _ _)) with r|⟨j,_,rfl⟩
  · exact (fold_inc b h (le_of_lt r)).trans (le_add_of_nonneg_right w)
  have e : (fun n => K (a +ₘ n)) = fun n => J (a +ₘ n) := funext fun n => t _ (leP _ _)
  have f := p (a +ₘ j)
  rw [fold_append c] at f
  rw [fold_append b,e]
  exact add_le_add_right ((le_add_of_nonneg_left l).trans f) _

theorem running_series (u : ∃ a, ∀ i, a ≤ i → ¬isRevealed 2 S₁ i)
    (v : series (freeError d 0 2 S₁ x)) (h : observes d x = z) : series (quadratic d z x) := by
  obtain ⟨a,t⟩ := u
  refine eventual_series v (quadraticC d z x) a ?_ (fun _ => childVariance_nonneg _ _ _) ?_
  · intro i r
    rw [freeError,ite_eq_right (t i r),rowQ,h]; rfl
  intro i
  unfold freeError; split
  · exact le_rfl
  exact childVariance_nonneg _ _ _

theorem safe_exists (r : series (quadratic d z x)) : ∃ k, safeTail d z k x := by
  obtain ⟨c,v,p⟩ := r
  have w : 0 ≤ v := (fold_nonnegative c (n:=0) (fun _ _ => childVariance_nonneg _ _ _)).trans (p 0)
  by_contra b
  have e (n : N M) : ∃ i, ordVal n ≤ 8 * running d z x i := by
    apply D.ind (r:=fun n => ∃ i, ordVal n ≤ 8 * running d z x i) _ _ _ n
    · apply D.exN
      exact (ordV (Num.norm (V.root M)).up).le ((SV.const _).mul (c.folded (Num.norm (V.last _))))
    · exact ⟨0,by rw [ord_zero,running,fold_zero c,mul_zero]⟩
    rintro j ⟨k,h⟩
    by_contra q
    apply b
    refine ⟨k,fun i _ => ?_⟩
    have t : 8 * running d z x i < ordVal (S j) := lt_of_not_ge (fun u => q ⟨i,u⟩)
    rw [ord_succ] at t
    unfold room; grind only
  obtain ⟨n,q⟩ := density_small (show 0 ≤ 8*v by grind only) zero_lt_one
  obtain ⟨i,g⟩ := e (pow n)
  have h : period n ≤ 8*v := g.trans (mul_le_mul_of_nonneg_left (p i) (by grind only))
  have t := mul_le_mul_of_nonneg_right h (step_nonnegative n)
  rw [density_inverse] at t
  exact q.not_ge t

theorem no_free_tail (ad : AD M) (s : conullAt d (settled d 0 2 S₁))
    (u : ∃ a, ∀ i, a ≤ i → ¬isRevealed 2 S₁ i) : False := by
  obtain ⟨z,E,e,h⟩ := section_core d ad s
  exact safety_impossible d ad e (fun _ t => (h _ t).2)
    (fun _ t => safe_exists d (running_series d u (h _ t).1.2.2.1 (h _ t).2.1))

def revealedSystem :=
  ∃ T, deterministic d 0 2 T ∧ (∃ a, ∀ i, a ≤ i → isRevealed 2 T i) ∧
    conullAt d (fun x => settled d 0 2 T x ∧ ∃ n, follows d x n)

theorem revealed_only (ad : AD M) (g : choiceSystems d) : revealedSystem d := by
  obtain ⟨T,U,V,t,_,_,⟨E,e,v⟩,a⟩ := g
  have w : conullAt d (settled d 0 2 T) := ⟨E,e,fun x r => (v x r).1⟩
  have y := a.resolve_right (no_free_tail d ad w)
  exact ⟨T,t,y,E,e,fun x r => ⟨(v x r).1,follows_full d y (v x r).1⟩⟩

theorem observation_revealed_tail (ad : AD M) (e : obstructs p G B) :
    ∃! μ, ∃ h : NativeFair M μ, blockComparison (M:=M) ⟨G,B,μ,p,h,e⟩ ∧
      jointGap (M:=M) ⟨G,B,μ,p,h,e⟩ ∧ straightSystems (M:=M) ⟨G,B,μ,p,h,e⟩ ∧
      choiceSystems (M:=M) ⟨G,B,μ,p,h,e⟩ ∧ revealedSystem (M:=M) ⟨G,B,μ,p,h,e⟩ := by
  obtain ⟨μ,⟨h,b,y,s,t⟩,r⟩ := observation_tail_choice ad e
  exact ⟨μ,⟨h,b,y,s,t,revealed_only _ ad t⟩,fun _ q =>
    r _ ⟨q.choose,q.choose_spec.1,q.choose_spec.2.1,q.choose_spec.2.2.1,q.choose_spec.2.2.2.1⟩⟩
end IU881.Freeze.Block.Fourier
