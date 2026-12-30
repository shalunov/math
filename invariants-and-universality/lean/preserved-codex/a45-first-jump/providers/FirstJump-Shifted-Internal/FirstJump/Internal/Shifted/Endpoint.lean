import FirstJump.Internal.Shifted.Fields
import FirstJump.Minima.Internal
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Internal.Shifted
open Classical RR.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ} {x y z : Γ → Real M} {i j k : Γ → N M}

open RR.Internal.Chart RR.Internal.Consumer Computes
variable {B b X Y r s t a c m : Real M} {n v k₀ : N M}


variable {L : Real M → Real M → Prop} {F : Real M → M.obj}
variable {f β C τ μ : Real M → Real M} {d : N M}

def ForMinimum (y v : Real M) :=
  ∀ m, Minima.Internal.RandomMinimum y m → Minima.Internal.TwoTests y v m

theorem source_of_minima (a : Minima.Internal.At F ForMinimum X) : Source F X := by
  obtain ⟨v,h,t⟩ := a
  intro m r q e
  obtain ⟨V,W,⟨f,p,l⟩,⟨g,u,w⟩,b,j⟩ := t m q
  exact from_streams (Computes.trans ((degree_eq _ _).mp (h.symm.trans e)).1 p) l
    (Computes.trans (Minima.Internal.RandomMinimum.jump_le q) u) w
    (fun n => (j n).1) (fun n => (j n).2) b

theorem source_cofinal (c : Minima.Internal.Cofinal (Minima.Internal.At F ForMinimum)) :
    Cofinal (Source F) := by
  intro x
  obtain ⟨y,p,r⟩ := c x
  exact ⟨y,p,source_of_minima r⟩

theorem condition_transfer (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (u : OnCone (Raises F)) (c : Minima.Internal.Cofinal (Minima.Internal.At F ForMinimum)) :
    OnCone (fun b => ∀ B, Coordinates B → ∃ m, Common b B m ∧
      AE (fun t => ∀ r, F (present b B t) = degree r → ∃ d, ConditionP b B m t r d)) :=
  condition_p ad dc f u (source_cofinal c)

theorem select_transfer (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (u : OnCone (Raises F)) (c : Minima.Internal.Cofinal (Minima.Internal.At F ForMinimum))
    (dL : BiRegion M L) (a : ∀ b B, L b B → Coordinates B) (sec : ∀ b, ∃ B, L b B) :
    ∃ d v β C τ μ, Parameters F L d v β C τ μ := by
  have p (b : Real M) : ∃ B, Coordinates B ∧ L b B := by
    obtain ⟨B,q⟩ := sec b
    exact ⟨B,a _ _ q,q⟩
  obtain ⟨d,v,h⟩ := select_family ad dc f u (source_cofinal c) dL p
  exact ⟨d,v,parameters dL a h⟩

theorem select_transfer_graph (ad : AD M) (dc : DC M) {H : M.obj}
    (f : MapsDegrees M H) (u : OnCone (Raises (pull M H)))
    (c : Minima.Internal.Cofinal (Minima.Internal.At (pull M H) ForMinimum))
    (dL : BiRegion M L) (a : ∀ b B, L b B → Coordinates B) (sec : ∀ b, ∃ B, L b B) :
    ∃ d v β C τ μ, Parameters (pull M H) L d v β C τ μ :=
  select_transfer ad dc (pull_degree f) u c dL a sec

theorem Parameters.continuous (h : Parameters F L d f β C τ μ) (x : Real M) (n : N M) :
    ∃ k, ∀ y, Agree x y k → Agree (β x) (β y) n ∧ Refines n (C x) (C y) := by
  obtain ⟨k,q⟩ := decode_continuous (h.coords x) (β x) (τ x) n
  refine ⟨k,fun y u => q _ _ (τ y) (h.coords y) ?_⟩
  rw [←(h.decode x).1,←(h.decode y).1]
  exact h.selected.continuous u

theorem Parameters.closed (h : Parameters F L d f β C τ μ) (x : Real M)
    (g : ¬K (β x) (Names (C x)) m) :
    ∃ k, ∀ y m', Agree x y k → Agree m m' k → ¬K (β y) (Names (C y)) m' :=
  upper_open g x β C rfl rfl (h.continuous x)

theorem Parameters.rows (h : Parameters F L d f β C τ μ) (x : Real M)
    {u : Real M} {j₀ : N M} (g : Raw (β x) (C x) m u j₀ n s) :
    ∃ k, ∀ y m' u' s', Agree x y k → Agree m m' k → Agree u u' k → Agree s s' k →
      Raw (β y) (C y) m' u' j₀ n s' := by
  obtain ⟨k,a⟩ := selected_open h.selected (h.coords x) (h.decode x).1 g
  exact ⟨k,fun y m' u' s' => a y _ _ _ m' u' s' (h.coords y) (h.decode y).1⟩

end FirstJump.Internal.Shifted
