import IU881PairedRows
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

def nearType (m : Nat) (P : Prop) (q : SR M) :=
  (P → 1-q < density (width M 5)) ∧
  (¬P → density (width M m) - density (width M 5) < q ∧ q < density (width M m) + density (width M 5))

theorem no_mixed {P Q R : Prop} (z : interval r₁) (u : nearType 2 P r₁) (v : nearType 2 Q r₂)
    (p : nearType 4 R (r₁*r₂)) (h : P) (g : ¬Q) : False := by
  obtain ⟨b,c,e⟩ := short_mesh M
  have q := u.1 h
  obtain ⟨i,j⟩ := v.2 g
  have a : 0 < r₂ := by grind only
  have w : 1 ≤ 2*r₁ := by grind only
  have y := mul_le_mul_of_nonneg_right w a.le
  have t := mul_le_mul_of_nonneg_right z.2 a.le
  by_cases s : R
  · have k := p.1 s; grind only
  have k := (p.2 s).2; grind only

theorem equal_types {P Q R : Prop} (z : interval r₁) (g : interval r₂)
    (u : nearType 2 P r₁) (v : nearType 2 Q r₂)
    (p : nearType 4 R (r₁*r₂)) : P ↔ Q := by
  refine ⟨fun h => byContradiction (no_mixed z u v p h),?_⟩
  rw [mul_comm] at p
  exact fun h => byContradiction (no_mixed g v u p h)

variable {S₁ S₂ S₃ : N M → M.obj}

theorem pair_types (ad : AD M) (t : tendsToRow d 0 2 S₁ x)
    (u : tendsToRow d 0 4 S₂ x) (v : tendsToRow d (width M 2) 4 S₃ x) :
    ∃ a, ∀ i, a ≤ i → (isRevealed 2 S₁ i ↔ isRevealed 2 S₁ (S i)) := by
  have p := density_pos (width M 5)
  obtain ⟨j,b⟩ := t _ p
  obtain ⟨k,c⟩ := u _ p
  obtain ⟨r,f⟩ := v _ p
  refine ⟨j +ₘ ev (k +ₘ r),fun i e => ?_⟩
  have s := ll (leP _ _) e
  have l := ll (leQ _ _) e
  have y : nearType 2 (isRevealed 2 S₁ i) (realized d 0 2 x i) := b i s
  have z : nearType 2 (isRevealed 2 S₁ (S i)) (realized d 0 2 x (S i)) :=
    b _ (ll s (le_of_lt (next i)))
  obtain ⟨n,w⟩ := parity i
  have g : k +ₘ r ≤ n := by
    rcases total (k +ₘ r) n with h|h
    · exact h
    have a : i ≤ S (ev n) := w.elim (fun o => o.symm ▸ le_of_lt (next _)) (fun o => Or.inl o)
    exact (nlt (ll l a) (evlt h)).elim
  have o (R : Prop) := equal_types (R:=R) (realized_unit d ad 0 2 x i) (realized_unit d ad 0 2 x (S i)) y z
  rcases w with h|h
  · have q := c n (ll (leP _ _) g)
    have a := corresponding d ad ((pair_start n).1.trans (congrArg (start 0 2) h.symm)) x
    rw [a] at q
    exact o (R:=isRevealed 4 S₂ n) q
  have q := f n (ll (leQ _ _) g)
  have a := corresponding d ad ((pair_start n).2.trans (congrArg (start 0 2) h.symm)) x
  rw [a] at q
  exact o (R:=isRevealed 4 S₃ n) q

def eventualType (T : N M → M.obj) :=
  (∃ a, ∀ i, a ≤ i → isRevealed 2 T i) ∨ (∃ a, ∀ i, a ≤ i → ¬isRevealed 2 T i)

theorem classified (p : realSequence M S₁)
    (h : ∃ a, ∀ i, a ≤ i → (isRevealed 2 S₁ i ↔ isRevealed 2 S₁ (S i))) : eventualType S₁ := by
  obtain ⟨a,e⟩ := h
  have t (n : N M) : a ≤ n → (isRevealed 2 S₁ a ↔ isRevealed 2 S₁ n) := by
    apply D.ind (r:=fun i => a ≤ i → (isRevealed 2 S₁ a ↔ isRevealed 2 S₁ i)) _ _ _ n
    · let i := Num.norm (V.root M)
      exact ((Num.const a).le i).imp ((isRevealedD p 2 (Num.const _)).iff (isRevealedD p 2 i))
    · rintro (rfl|u)
      · exact Iff.rfl
      exact (lt0 _ u).elim
    rintro i ih (rfl|u)
    · exact Iff.rfl
    exact (ih (ltS.mp u)).trans (e i (ltS.mp u))
  by_cases v : isRevealed 2 S₁ a
  · exact .inl ⟨a,fun i u => (t i u).mp v⟩
  exact .inr ⟨a,fun i u w => v ((t i u).mpr w)⟩
end IU881.Freeze.Block.Fourier
