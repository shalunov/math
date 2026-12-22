module

public import GraphHostPooling

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root

variable {X : Type u} [Nonempty X] {κ : Cardinal.{u}}

def UnrootedJoint (M : Bool) (P : X → PointedCode κ) (p : Cardinal.{u}) : Prop :=
  (∀ c : Cardinal.{u}, rootLoss κ p ≤ c ↔
    CofinalAt (fun (x : X) (Y : CappedGraph κ) => UnrootedValMode M (P x).base Y.val) c) ∧
  (∀ c : Cardinal.{u}, rootLoss κ p ≤ c ↔
    CofinalAt (fun (x : X) (Y : GraphCode κ) => UnrootedValMode M (P x).base Y) c)

private def forgetCappedRoot (Y : CappedPointed κ) : CappedGraph κ :=
  ⟨Y.val.base,Y.property⟩

private theorem rooted_forget {M : Bool} {A B : PointedCode κ} (h : RootedValMode M A B) :
    UnrootedValMode M A.base B.base := by
  obtain ⟨f,_,hval,hdis⟩ := h
  exact ⟨f,hval,hdis⟩

/-- Replace each unrooted member by all its possible markings. No class or
connectedness hypothesis on the arbitrary hosts is needed. -/
private theorem allRootChoices {M : Bool} {P : X → PointedCode κ} {c : Cardinal.{u}}
    (h : CofinalAt (fun x (Y : GraphCode κ) => UnrootedValMode M (P x).base Y) c) :
    1 ≤ c ∧ CofinalAt (fun x (Y : PointedCode κ) => RootedValMode M (P x) Y) (c*κ) := by
  obtain ⟨S,hS,hcover⟩ := h
  have hsN : Nonempty S := by
    obtain ⟨Y,hY,_⟩ := hcover Classical.ofNonempty
    exact ⟨⟨Y,hY⟩⟩
  have hc : 1 ≤ c :=
    (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr hsN)).trans hS
  let mark : (Σ Y : S, Y.val.verts) → PointedCode κ := fun a => ⟨a.1.val,a.2⟩
  have hm : Cardinal.mk (Σ Y : S, Y.val.verts) ≤ c * κ := by
    rw [Cardinal.mk_sigma]
    calc
      _ ≤ Cardinal.sum (fun _ : S => κ) := Cardinal.sum_le_sum _ _ fun Y => Y.val.cardVertsLe
      _ = Cardinal.mk S * κ := Cardinal.sum_const' _ _
      _ ≤ c * κ := mul_le_mul' hS le_rfl
  refine ⟨hc,⟨Set.range mark,Cardinal.mk_range_le.trans hm,?_⟩⟩
  intro x
  obtain ⟨Y,hY,f,hval,hdis⟩ := hcover x
  exact ⟨⟨Y,f (P x).root⟩,⟨⟨⟨Y,hY⟩,f (P x).root⟩,rfl⟩,f,rfl,hval,hdis⟩

omit [Nonempty X] in
private theorem unorderedPoolUpper (hκ : ℵ₀ ≤ κ) {M : Bool}
    {P : X → PointedCode κ}
    (h : CofinalAt (fun x (Y : CappedPointed κ) => RootedValMode M (P x) Y.val) κ) :
    ∃ Z : CappedGraph κ, ∀ x, UnrootedValMode M (P x).base Z.val := by
  obtain ⟨S,hS,hcover⟩ := h
  let F : S → CappedGraph κ := fun a => forgetCappedRoot a.val
  refine ⟨poolHost hκ F hS,?_⟩
  intro x
  obtain ⟨Y,hY,hf⟩ := hcover x
  exact unrootedValMode_trans (rooted_forget hf) (intoPoolHost hκ F hS M ⟨Y,hY⟩)

/-- Rooted tables at all budgets imply the exact unrooted loss factor,
without a degree cap on lower-bound hosts. The only geometric operation
used is the saturated disjoint inclusion of each pooled summand. -/
theorem unrooted_from_rooted (hκ : ℵ₀ ≤ κ) (M : Bool) (P : X → PointedCode κ)
    (p : Cardinal.{u})
    (hc : ∀ c : Cardinal.{u}, p ≤ c ↔
      CofinalAt (fun x (Y : CappedPointed κ) => RootedValMode M (P x) Y.val) c)
    (ha : ∀ c : Cardinal.{u}, p ≤ c ↔
      CofinalAt (fun x (Y : PointedCode κ) => RootedValMode M (P x) Y) c) :
    UnrootedJoint M P p := by
  have hu (c : Cardinal.{u}) (h : rootLoss κ p ≤ c) :
      CofinalAt (fun x (Y : CappedGraph κ) => UnrootedValMode M (P x).base Y.val) c := by
    obtain ⟨hc1,hp⟩ := (rootLoss_le_iff hκ).mp h
    by_cases hsmall : c ≤ κ
    · have hpκ : p ≤ κ := hp.trans ((mul_le_mul' hsmall le_rfl).trans_eq (Cardinal.mul_eq_self hκ))
      obtain ⟨Z,hZ⟩ := unorderedPoolUpper hκ ((hc κ).mp hpκ)
      exact ⟨{Z},(Cardinal.mk_singleton Z).trans_le hc1,fun x => ⟨Z,Set.mem_singleton _,hZ x⟩⟩
    · have hle : κ ≤ c := le_of_not_ge hsmall
      rw [Cardinal.mul_eq_left (hκ.trans hle) hle (Cardinal.aleph0_pos.trans_le hκ).ne'] at hp
      exact cofinalAt_of_coding id forgetCappedRoot (fun _ _ h => rooted_forget h) c ((hc c).mp hp)
  have ht (c : Cardinal.{u}) :
      CofinalAt (fun x (Y : CappedGraph κ) => UnrootedValMode M (P x).base Y.val) c →
        CofinalAt (fun x (Y : GraphCode κ) => UnrootedValMode M (P x).base Y) c :=
    cofinalAt_of_coding id Subtype.val (fun _ _ h => h) c
  have hl (c : Cardinal.{u})
      (h : CofinalAt (fun x (Y : GraphCode κ) => UnrootedValMode M (P x).base Y) c) :
      rootLoss κ p ≤ c := by
    obtain ⟨hc1,hc'⟩ := allRootChoices h
    exact (rootLoss_le_iff hκ).mpr ⟨hc1,(ha (c*κ)).mpr hc'⟩
  exact ⟨fun c => ⟨hu c,fun h => hl c (ht c h)⟩,
    fun c => ⟨fun h => ht c (hu c h),hl c⟩⟩

theorem rootedValMode_true {A B : PointedCode κ} :
    RootedValMode true A B ↔ RootedIsoValEmb A B := by simp [RootedValMode,RootedIsoValEmb]

theorem rootedValMode_false {A B : PointedCode κ} :
    RootedValMode false A B ↔ RootedValEmb A B := by simp [RootedValMode,RootedValEmb]

theorem unrooted_from_isometric_joint (hκ : ℵ₀ ≤ κ) {I : Type u} {b : I → Cardinal.{u}}
    [Nonempty (Tuple b)] (P : Tuple b → PointedCode κ) (h : RootedIsoCount P) :
    UnrootedJoint true P (Order.cof (Tuple b)) := by
  apply unrooted_from_rooted hκ
  · intro c
    simpa only [rootedValMode_true] using h.2.1 c
  · intro c
    simpa only [rootedValMode_true] using h.2.2 c

variable {I : Type u} [Nonempty I] {b : I → Cardinal.{u}}

private instance tupleNonempty : Nonempty (Tuple b) := ⟨fun _ => ⟨∅,⊥⟩⟩

theorem unrooted_root_induced (s : Scales I κ b) :
    UnrootedJoint false (pack s) (Order.cof (Tuple b)) := by
  apply unrooted_from_rooted s.lambdaInfinite
  · intro c
    simpa only [rootedValMode_false] using rootedUnsubdividedInternal s c
  · intro c
    simpa only [rootedValMode_false] using rootedUnsubdividedCover s c

/-- Both unrooted clauses of the printed singular theorem, at every cover
budget: induced before subdivision and isometric before or after any
uniform positive-length subdivision. -/
theorem uni_val_root_singular_forget (κ : Cardinal.{u}) (hSing : κ.IsSingular)
    (S : Set Cardinal.{u}) (hInf : ∀ i ∈ S, ℵ₀ ≤ i) (hBelow : ∀ i ∈ S, i < κ)
    (hIndex : ∀ i ∈ S, Cardinal.mk S ≤ Cardinal.lift.{u+1} i)
    (hCof : ∀ d < κ, ∃ i ∈ S, d ≤ i) :
    ∃ (J : Type u) (e : J ≃ S) (hJ : Nonempty J),
      letI := hJ
      ∃ s : Scales J κ (fun i : J => (e i).1),
        UnrootedJoint false (pack s) (Order.cof (Tuple (fun i : J => (e i).1))) ∧
        UnrootedJoint true (pack s) (Order.cof (Tuple (fun i : J => (e i).1))) ∧
        ∀ n : ℕ, UnrootedJoint true (packUniform n s) (Order.cof (Tuple (fun i : J => (e i).1))) := by
  obtain ⟨J,e,hJ,s,h₁,_,h₂⟩ := uni_val_root_singular_all_lengths κ hSing S hInf hBelow hIndex hCof
  let _ : Nonempty J := hJ
  exact ⟨J,e,hJ,s,unrooted_root_induced s,unrooted_from_isometric_joint s.lambdaInfinite _ h₁,
    fun n => unrooted_from_isometric_joint s.lambdaInfinite _ (h₂ n)⟩

#print axioms unrooted_from_rooted
#print axioms uni_val_root_singular_forget

end IU.Root
