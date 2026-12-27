import IU881EncodedEdge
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

theorem prefix_sum (d : NativeFair M μ) (p : UnitRail M P) (h : Level k a) :
    integ M μ P (inputCell M a) = integ M μ P (inputCell M (extend a 0)) +
      integ M μ P (inputCell M (extend a 1)) := by
  have t := integral_add p d
  have e := additive_marked_fork t.law (actualBorel_sigma M).2.1 h
  have y (a : N M) : M.mem (inputCell M a) (ActualBorel M) := native_borel_cylinder _ _
  simp only [marked,meet_top (y _)] at e
  unfold integ; rw [e,cv_add (t.unit (y _)) (t.unit (y _))]

theorem sum_over_prefix (d : NativeFair M μ) (p : UnitRail M P)
    (b : ∀ a, Level (width M β) a → integ M μ P (inputCell M a) ≤ δ) :
    integ M μ P (IU882.C M) ≤ period (width M β) * δ := by
  induction β generalizing δ with
  | zero =>
    have a := b (Cyl (zeroTape M) 0) ⟨_,rfl⟩
    rw [inputCell_eq,tapeCylinder_zero] at a
    change _ ≤ period 0 * δ
    rw [period,pow_zero,ord_one,_root_.one_mul]; exact a
  | succ n ih =>
    change _ ≤ period (S (width M n)) * δ
    rw [period_next]
    apply le_trans (ih (δ:=δ+δ) ?_) (by grind only)
    intro a h
    rw [prefix_sum d p h]
    have j := b _ (IU821FO.child h (.inl rfl))
    have i := b _ (IU821FO.child h (.inr rfl))
    grind only

theorem finite_envelope {ι : Type*} {s : Set ι} (f : s.Finite) (M : Model.{u}) :
    ∃ c : SR M, 0 ≤ c ∧ ∀ (n : N M) (η : SR M) (H : ι → N M → SR M)
      (T : N M → SR M), RC T →
      (∀ x ∈ s, RC (H x) ∧ (∀ i, 0 ≤ H x i) ∧ fold n (H x) ≤ η) →
      (∀ i, i < n → T i ≤ 0 ∨ ∃ x ∈ s, T i ≤ H x i) → fold n T ≤ c*η := by
  induction s,f using Set.Finite.induction_on with
  | empty =>
    refine ⟨0,le_rfl,fun n η H T t _ w => ?_⟩
    have a := fold_mono (n:=n) t RC.zero (fun i l =>
      (w i l).elim id (fun ⟨_,y,_⟩ => y.elim))
    rw [fold_nil] at a; grind only
  | @insert a s _ _ ih =>
    obtain ⟨c,h,p⟩ := ih
    refine ⟨c+1,by grind only,fun n η H T t b w => ?_⟩
    obtain ⟨l,u,y⟩ := b a (.inl rfl)
    have q := t.sub l
    have v := p n η H _ q (fun i g => b i (.inr g)) (fun i j => by
      have z := u i
      rcases w i j with e|⟨x,g,e⟩
      · exact .inl (by grind only)
      rcases g with rfl|g
      · exact .inl (by grind only)
      exact .inr ⟨x,g,by grind only⟩)
    have e := fold_add q l n
    have g : (fun i => T i - H a i + H a i) = T := by funext i; grind only
    rw [g] at e; grind only

theorem finite_major {ι : Type*} {s : Set ι} (f : s.Finite) (V : ι → SR M → Prop)
    (h : ∀ x ∈ s, ∃ c : SR M, 0 ≤ c ∧ V x c)
    (p : ∀ x ∈ s, ∀ a b, a ≤ b → V x a → V x b) :
    ∃ c : SR M, 0 ≤ c ∧ ∀ x ∈ s, V x c := by
  induction s,f using Set.Finite.induction_on with
  | empty => exact ⟨0,le_rfl,fun _ w => w.elim⟩
  | @insert a s _ _ ih =>
    obtain ⟨w,u,v⟩ := h a (.inl rfl)
    obtain ⟨c,b,t⟩ := ih (fun x g => h x (.inr g)) (fun x g => p x (.inr g))
    refine ⟨w+c,by grind only,?_⟩
    rintro x (rfl|g)
    · exact p x (.inl rfl) w _ (by grind only) v
    exact p x (.inr g) c _ (by grind only) (t x g)

def edgeRow (δ : SR M) (n : N M) (i : Arrow M β m) :=
  means M d.μ (IU882.C M) (movedVector d δ n i)

theorem light_edges (ad : AD M) (p : conullAt d (edgesFinite d β m)) (z : 0 < width M m)
    (h : 0 < ε) : ∃ δ, 0 < δ ∧ narrow δ ∧ ∀ n : N M, ∀ i ∈ arrows M β m,
      fold (pow n) (edgeRow d δ n i) ≤ ε := by
  obtain ⟨k,g⟩ := density_small (δ:=4) (by grind only) h
  let V (i : Arrow M β m) (c : SR M) := ∀ t, narrow t → ∀ n : N M,
    fold (pow n) (edgeRow d t n i) ≤ 2*density k + 2*t*t*c
  obtain ⟨c,b,w⟩ := finite_major (finite_arrows M β m z) V
    (fun i y => one_edge_bound d ad p i y k) (fun i _ a b l u t r n => by
      have s := mul_self_nonneg t
      have y := mul_le_mul_of_nonneg_left l (show 0 ≤ 2*t*t by grind only)
      exact (u t r n).trans (by grind only))
  obtain ⟨t,r,v,j⟩ := delta_choice b (show 0 < ε - 2*density k by grind only)
  exact ⟨t,r,v,fun n i y => (w i y t v n).trans (by grind only)⟩
end IU881.Freeze.Block.Fourier
