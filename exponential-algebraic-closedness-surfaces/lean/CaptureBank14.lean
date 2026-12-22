module
public import JointCapture14
public import ChartBank14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Capture14
open Geo SurfaceCount SurfaceSigns Trace14
variable {I α : Type} {b : Bool} {U : Set (α → ℂ)}

def scalarClock (f : ℝ → ℝ) : Space 1 → Space 1 := fun u _ => f (u 0)
def clockFamily {n : ℕ} (F : (I → ℝ) → ℝ → Space n) (j : Fin n) : Set (Space 1 → Space 1) :=
  {g | (∃ c, g = scalarClock (fun _ => c)) ∨
    ∃ p a d, g = scalarClock (fun t => F p (a+d*t) j)}

def constantBank (b : Bool) : Bank b 1 1 where
  Param := Fin 1
  finite := inferInstance
  eval := fun p _ _ => p 0
  form := by intro j α U x z y hx hz hy; exact eq (hx 0) hy

def clockBank {n : ℕ} [Fintype I] {F : (I → ℝ) → ℝ → Space n} (hf : Curve b F) (j : Fin n) :
    Bank b 1 1 where
  Param := I ⊕ Bool
  finite := inferInstance
  eval := fun p u _ => F (p ∘ Sum.inl) (p (.inr false) + p (.inr true)*(u 0)) j
  form := by
    intro _ α U p u y hp hu hy
    exact hf j (x := fun a => p a ∘ Sum.inl) (fun k => hp (.inl k))
      (Ruled.add_term (hp (.inr false)) (Ruled.mul_term (hp (.inr true)) (hu 0))) hy

theorem clock_catalogue {n : ℕ} [Fintype I] {F : (I → ℝ) → ℝ → Space n}
    (hf : Curve b F) (j : Fin n) : Catalogue b (clockFamily F j) := by
  let D : Fin 2 → Bank b 1 1 := ![constantBank b,clockBank hf j]
  refine ⟨2,D,?_⟩
  rintro f (⟨c,rfl⟩|⟨q,a,d,rfl⟩)
  · exact ⟨0,fun _ => c,rfl⟩
  exact ⟨1,Sum.elim q (fun t => if t then d else a),rfl⟩

theorem recipe_clock {n : ℕ} {F : (I → ℝ) → ℝ → Space n} {g : ℝ → Space n}
    (h : Recipe F g) (j : Fin n) : scalarClock (fun t => g t j) ∈ clockFamily F j := by
  rcases h with ⟨c,eqc⟩|⟨p,a,d,eqd⟩
  · exact Or.inl ⟨c j,by funext t k; change g _ j = _;rw [eqc]; rfl⟩
  exact Or.inr ⟨p,a,d,by funext t k;change g _ j = _;rw [eqd]; rfl⟩

theorem marked_bank [Fintype I] {R : (I → ℝ) → ℝ → ℝ → Prop} {f : (I → ℝ) → Space 2 → ℝ}
    (u : Scalar b) (hR : Rel b R) (hf : SliceGraph b f)
    (hbox : ∀ x t y, R x t y → |t| ≤ 1 ∧ |y| ≤ 1 ∧ |f x ![t,y]| ≤ 1) (r : ℕ) :
    ∃ W : Set (Space 1 → Space 1), Catalogue b W ∧ (∀ c, scalarClock (fun _ => c) ∈ W) ∧
      ∃ K B : ℕ, ∀ x, ∃ Q : Fin K → Sheet r B 3,
      ∀ t ∈ Icc (0:ℝ) 1, (∃ y, R x t y) → ∃ i a, a ∈ Ioo (0:ℝ) 1 ∧ (Q i).val 0 0 a = t ∧ scalarClock ((Q i).val 0 0) ∈ W ∧
        ∀ s ∈ Ioo (0:ℝ) 1, let z := fun j => (Q i).val j 0 s
          R x (z 0) (z 1) ∧ f x ![z 0,z 1] = z 2 := by
  obtain ⟨g,hg,sel⟩ := sample u hR
  let G (x : I → ℝ) (t : ℝ) : Space 3 := ![t,g x t,f x ![t,g x t]]
  let P (x : I → ℝ) (t : ℝ) := R x t (g x t)
  obtain ⟨K,H⟩ := Trace14.uniform_curves (f := G) (P := P) u (mark_curve hf hg) (active_test hR hg) r
  refine ⟨clockFamily (walk G) 0,clock_catalogue (F := walk G) (walk_form (f := G) (mark_curve hf hg)) 0,fun c => Or.inl ⟨c,rfl⟩,K,speed 3,fun x => ?_⟩
  obtain ⟨Q,hQ⟩ := H x (fun t ht j => by
    obtain ⟨h0,h1,h2⟩ := hbox x t _ ht
    fin_cases j;exact h0;exact h1;exact h2)
  refine ⟨Q,fun t ht ⟨y,hy⟩ => ?_⟩
  have hv : P x t := sel x t ⟨y,abs_le.mp (hbox x t y hy).2.1,hy⟩
  obtain ⟨i,a,ha,he,hi,recipe⟩ := hQ (G x t) ⟨t,ht,hv,rfl⟩
  refine ⟨i,a,ha,he 0,recipe_clock recipe 0,fun s hs => ?_⟩
  obtain ⟨w,_,hw,eqw⟩ := hi s hs
  change (fun z : Space 3 => R x (z 0) (z 1) ∧ f x ![z 0,z 1] = z 2) (fun j => (Q i).val j 0 s)
  rw [← eqw]
  exact ⟨hw,rfl⟩
end EAC.ResultI.Count.HP.Uniform.Capture14
end
