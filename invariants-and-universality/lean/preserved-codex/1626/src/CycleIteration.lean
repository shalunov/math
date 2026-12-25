module
public import CycleSignature

@[expose] public section
namespace InvariantsUniversality.BorelCycles
open scoped Cardinal Classical
open Function
noncomputable section

/-! The level construction in §16.2.6, lines 2963–2975.
The hypothesis on a form requires equality in the prescribed target.
In particular it does not allow a new output embedding. -/

variable {K L : Type} [AddCommGroup L] [MeasurableSpace L]
variable {I J : Type} {n : J → ℕ} {src : ∀ j, Fin (n j + 1) → I} {out : J → I}

abbrev Form (r : ℕ) (X Y : Type) [AddCommGroup X] [AddCommGroup Y] :=
  MultilinearMap ℤ (fun _ : Fin (r + 1) => X) Y

def Represents (K : Type) {r : ℕ} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (F : Form r X Y) : Prop :=
  ∀ (A : Fin (r + 1) → Type) [∀ i, AddCommGroup (A i)], (∀ i, #(A i) ≤ #K) →
    ∀ f : MultilinearMap ℤ A Y,
      ∃ e : ∀ i, A i →ₗ[ℤ] X, ∀ x, F (fun i => e i (x i)) = f x

def FixedForm (K : Type) (r : ℕ) (X Y : Type) [AddCommGroup X] [MeasurableSpace X]
    [AddCommGroup Y] [MeasurableSpace Y] : Prop :=
  ∃ F : Form r X Y, Measurable F ∧ Represents K F

/-- Unary symbols only read a projection. -/
theorem unary_projection (K L : Type) [AddCommGroup L] [MeasurableSpace L] :
    FixedForm K 0 (ℕ → L) L := by
  let F : Form 0 (ℕ → L) L :=
    { toFun := fun v => v 0 0
      map_update_add' := by
        intro _ v i a b
        have e : i = 0 := by omega
        subst i
        simp
      map_update_smul' := by
        intro _ v i c a
        have e : i = 0 := by omega
        subst i
        simp }
  refine ⟨F, (measurable_pi_apply 0).comp (measurable_pi_apply 0), ?_⟩
  intro A _ _ f
  refine ⟨fun i => LinearMap.pi fun _ => f.toLinearMap 0 i, fun x => ?_⟩
  change f.toLinearMap 0 0 (x 0) = f x
  rw [MultilinearMap.toLinearMap_apply]
  congr 1
  funext i
  have e : i = 0 := by omega
  subst i
  exact update_self _ _ _

/-- Each occurrence has a whole infinite block for every output coordinate. -/
abbrev Address (n : J → ℕ) := Σ j, ℕ × Fin (n j + 1) × ℕ

abbrev Tower (L : Type) := ℕ → ℕ → L

def readBlock (c : Address n → ℕ) (j : J) (d m : ℕ) (k : Fin (n j + 1)) :
    Tower L →ₗ[ℤ] (ℕ → L) :=
  LinearMap.pi fun t =>
    (LinearMap.proj (φ := fun _ : ℕ => L) (c ⟨j,m,k,t⟩)).comp (LinearMap.proj (d+1))

def towerOperation (c : Address n → ℕ) (F : ∀ j, Form (n j) (ℕ → L) L) (j : J) :
    Form (n j) (Tower L) (Tower L) :=
  MultilinearMap.pi fun d => MultilinearMap.pi fun m =>
    (F j).compLinearMap (M₁ := fun _ => Tower L) (readBlock c j d m)

theorem towerOperation_measurable (c : Address n → ℕ)
    (F : ∀ j, Form (n j) (ℕ → L) L) (hF : ∀ j, Measurable (F j)) (j : J) :
    Measurable (towerOperation c F j) :=
  Measurable.of_eval fun d => Measurable.of_eval fun m => (hF j).comp
    (Measurable.of_eval fun k => Measurable.of_eval fun t =>
      (measurable_pi_apply (c ⟨j,m,k,t⟩)).comp
        ((measurable_pi_apply (d+1)).comp (measurable_pi_apply k)))

section Levels
omit [MeasurableSpace L]

variable {A : I → Type} [∀ i, AddCommGroup (A i)]

abbrev Level (A : I → Type) [∀ i, AddCommGroup (A i)] (L : Type) [AddCommGroup L] :=
  ∀ i, A i →ₗ[ℤ] (ℕ → L)

/-- Simultaneously store all chosen input homomorphisms. Repetitions
of the same sort in a single operation have different addresses. -/
theorem nextLevel (c : Address n → ℕ) (hc : Injective c)
    (F : ∀ j, Form (n j) (ℕ → L) L) (hF : ∀ j, Represents K (F j))
    (hA : ∀ i, #(A i) ≤ #K) (G : Operations n src out A) (u : Level A L) :
    ∃ v : Level A L, ∀ j m x,
      F j (fun k t => v (src j k) (x k) (c ⟨j,m,k,t⟩)) = u (out j) (G j x) m := by
  choose e he using fun j m => hF j (fun k => A (src j k)) (fun k => hA (src j k))
    (((LinearMap.proj (φ := fun _ : ℕ => L) m).comp (u (out j))).compMultilinearMap (G j))
  let cell (i : I) (j : J) (m : ℕ) (k : Fin (n j + 1)) : A i →ₗ[ℤ] (ℕ → L) :=
    if h : i = src j k then h.symm ▸ e j m k else 0
  let row (i : I) (a : Address n) : A i →ₗ[ℤ] L :=
    (LinearMap.proj (φ := fun _ : ℕ => L) a.2.2.2).comp (cell i a.1 a.2.1 a.2.2.1)
  let v : Level A L := fun i => LinearMap.pi (extend c (row i) 0)
  refine ⟨v, fun j m x => ?_⟩
  have eq (k : Fin (n j + 1)) (t : ℕ) :
      v (src j k) (x k) (c ⟨j,m,k,t⟩) = e j m k (x k) t := by
    change extend c (row (src j k)) 0 (c ⟨j,m,k,t⟩) (x k) = _
    rw [hc.extend_apply]
    change cell (src j k) j m k (x k) t = _
    simp [cell]
  rw [show (fun k t => v (src j k) (x k) (c ⟨j,m,k,t⟩)) = (fun k => e j m k (x k)) from
    funext fun k => funext (eq k)]
  exact he j m x

theorem tower_embedding (c : Address n → ℕ) (hc : Injective c)
    (F : ∀ j, Form (n j) (ℕ → L) L) (hF : ∀ j, Represents K (F j))
    (hA : ∀ i, #(A i) ≤ #K) (G : Operations n src out A)
    (b : ∀ i, A i →ₗ[ℤ] L) (hb : ∀ i, Injective (b i)) :
    ∃ e : ∀ i, A i →ₗ[ℤ] Tower L, (∀ i, Injective (e i)) ∧
      ∀ j x, towerOperation c F j (fun k => e (src j k) (x k)) = e (out j) (G j x) := by
  choose step hstep using nextLevel c hc F hF hA G
  let u : ℕ → Level A L := Nat.rec (motive := fun _ => Level A L)
    (fun i => LinearMap.pi fun _ => b i) (fun _ v => step v)
  let e (i : I) : A i →ₗ[ℤ] Tower L := LinearMap.pi fun d => u d i
  refine ⟨e, fun i x y h => hb i (congrFun (congrFun h 0) 0), ?_⟩
  intro j x
  funext d m
  exact hstep (u d) j m x
end Levels

/-- The countable iteration, with the exact endomorphism-family
input left explicit for arities at least two. -/
theorem sorted_iteration [Countable J] [StandardBorelSpace L]
    (ha : Measurable (fun p : L × L => p.1 + p.2))
    (hn : Measurable (fun x : L => -x))
    (base : ∀ (X : Type) [AddCommGroup X], #X ≤ #K → ∃ b : X →ₗ[ℤ] L, Injective b)
    (higher : ∀ j, 0 < n j → FixedForm K (n j) (ℕ → L) L) :
    Universal K n src out := by
  obtain ⟨c,hc⟩ := Countable.exists_injective_nat (Address n)
  have allForms (j : J) : FixedForm K (n j) (ℕ → L) L := by
    rcases Nat.eq_zero_or_pos (n j) with h | h
    · rw [h]
      exact unary_projection K L
    · exact higher j h
  unfold FixedForm at allForms
  choose F hm hF using allForms
  refine ⟨fun _ => Tower L, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => inferInstance, ?_, ?_, towerOperation c F, towerOperation_measurable c F hm, ?_⟩
  · intro i
    apply Measurable.of_eval
    intro d
    apply Measurable.of_eval
    intro m
    have ev : Measurable (fun x : Tower L => x d m) :=
      (measurable_pi_apply m).comp (measurable_pi_apply d)
    exact ha.comp ((ev.comp measurable_fst).prodMk (ev.comp measurable_snd))
  · exact fun _ => Measurable.of_eval fun d => Measurable.of_eval fun m =>
      hn.comp ((measurable_pi_apply m).comp (measurable_pi_apply d))
  · intro A _ hA G
    choose b hb using fun i => base (A i) (hA i)
    exact tower_embedding c hc F hF hA G b hb

#print axioms unary_projection
#print axioms towerOperation_measurable
#print axioms nextLevel
#print axioms tower_embedding
#print axioms sorted_iteration
end
end InvariantsUniversality.BorelCycles
