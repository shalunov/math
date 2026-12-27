import IU881GeneratorBank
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

/-- A level-free Poincaré inequality on all coded unit rails.
One elementary generator and one initial prefix attain the error budget. -/
theorem borel_gap (h : within m Φ) (d : NativeFair M μ) (w : m = 2 ∨ m = 4) (β : Nat) :
    ∃ γ, expense M μ β m Φ γ ∧ tapeCentered M μ β m Φ γ := by
  have i : 0 < width M m := llt (zle _) (width_lt (r:=0) (by omega : 0 < m))
  obtain ⟨γ,e,t⟩ := max_expense μ β i Φ
  refine ⟨γ,e,fun a u c v r p s q => ?_⟩
  have g := constant_pos M β m
  have b := period_pos (width M β)
  apply scale_vanish (δ:=5 * spectralConstant M β m + (3 + 4 * period (width M β))) (by grind only)
  intro n
  obtain ⟨Ψ,k,y,f,z⟩ := tag_approx d h β (S n) i
  obtain ⟨j,u₁,u₂⟩ := cylinder_gap w y d f
  have l := center_shift d h y z r p s q
  have a₁ := u₂ a u c v r p s q
  have b₁ := mul_le_mul_of_nonneg_left (expense_shift d h y z t u₁) g.le
  grind only

def prices (β m : Nat) (k : N M) (v : N M) := taggedPrice d (width M β) m v k

theorem prices_unit (ad : AD M) (β m : Nat) (k : N M) : within m (prices d β m k) :=
  fun v _ => tag_price_unit d ad (width M β) m v k

theorem edge_series (h : 0 < width M m) (y : allMotions d (width M β) h x)
    (i : Arrow M β m) (p : i ∈ arrows M β m) :
    CutSummable M (fun k => arrowPrice (prices d β m k) i x) := by
  rcases i with ⟨u,T,v⟩
  change star (width M m) u ∧ elementary T u v at p
  obtain ⟨g,j⟩ := p
  rcases j with ⟨n,q,t,rfl⟩|⟨r,q,rfl,rfl⟩|⟨r,p,s,q,e,rfl,rfl⟩
  · have w : T = prefixFlip (width M β) n h := t
    subst T
    exact (y.1 n q).2.2 _ _ ((prefix_acts q h).1 _ g).2
  · exact (y.2.1 _ (width_lt q) 0 (.inl rfl)).2.2 _ _
      ((translation_acts _ (width_lt q) h (.inl rfl)).1 _ g).2
  exact (y.2.2 _ (width_lt p) _ (width_lt q) (width_ne e) 0 (.inl rfl)).2.2 _ _
    ((shear_acts _ (width_lt p) (width_lt q) (width_ne e) (.inl rfl)).1 _ g).2

def systemGap (β m : Nat) :=
  (∀ k : N M, ∃ γ, expense M d.μ β m (prices d β m k) γ ∧
    tapeCentered M d.μ β m (prices d β m k) γ) ∧
  ∀ Φ, within m Φ → ∃ γ, expense M d.μ β m Φ γ ∧ tapeCentered M d.μ β m Φ γ

def edgesFinite (β m : Nat) (x : Real M) :=
  ∀ i ∈ arrows M β m, CutSummable M (fun k => arrowPrice (prices d β m k) i x)

def jointGap :=
  systemGap d 0 2 ∧ systemGap d 0 4 ∧ systemGap d 2 4 ∧
    conullAt d (fun x => edgesFinite d 0 2 x ∧ edgesFinite d 0 4 x ∧ edgesFinite d 2 4 x)

theorem systems_gap (ad : AD M) (v : blockComparison d) : jointGap d := by
  have t {m : Nat} (b : Nat) (w : m = 2 ∨ m = 4) : systemGap d b m :=
    ⟨fun k => borel_gap (prices_unit d ad b m k) d.m w b,fun _ f => borel_gap f d.m w b⟩
  obtain ⟨U,e,h⟩ := v.2.2
  exact ⟨t _ (.inl rfl),t _ (.inr rfl),t _ (.inr rfl),U,e,fun x u =>
    ⟨edge_series d _ (h x u).1,edge_series d _ (h x u).2.1,edge_series d _ (h x u).2.2⟩⟩

theorem observation_spectral_gap (ad : AD M) (e : obstructs p G B) :
    ∃! μ, ∃ h : NativeFair M μ, blockComparison (M:=M) ⟨G,B,μ,p,h,e⟩ ∧
      jointGap (M:=M) ⟨G,B,μ,p,h,e⟩ := by
  obtain ⟨μ,⟨h,t⟩,r⟩ := observation_block_comparison ad e
  exact ⟨μ,⟨h,t,systems_gap _ ad t⟩,fun y z => r y ⟨z.choose,z.choose_spec.1⟩⟩
end IU881.Freeze.Block.Fourier
