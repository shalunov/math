import CountDefs

/-! §3.3.2, L450–452. Paths through listed vertices and an exact finite
component-size test. A row may be repeated, and inactive rows are blanks. -/
namespace InvariantsUniversality.CountArity
open Set Function Relation
open scoped Classical
universe u v
variable {A : Type u} {B : Type v}

def listed (ρ : B → A) (T : Set B) (b : ℕ → B) : Set A :=
  {x | ∃ i, b i ∈ T ∧ ρ (b i) = x}

/-- A path of length n from entry i to value y. Interior locations must be
active. Validity of both endpoints is imposed in the rooted test. -/
def walk (R : A → A → Prop) (ρ : B → A) (T : Set B) (b : ℕ → B) (i : ℕ) :
    ℕ → A → Prop :=
  Nat.rec (motive := fun _ => A → Prop) (fun y => ρ (b i) = y)
    (fun _ prev y => ∃ j, b j ∈ T ∧ prev (ρ (b j)) ∧ R (ρ (b j)) y)

theorem walk_succ (R : A → A → Prop) (ρ : B → A) (T : Set B) (b : ℕ → B) (i n : ℕ) (y : A) :
    walk R ρ T b i (n+1) y ↔ ∃ j, b j ∈ T ∧ walk R ρ T b i n (ρ (b j)) ∧ R (ρ (b j)) y :=
  Iff.rfl

def reached (R : A → A → Prop) (ρ : B → A) (T : Set B) (b : ℕ → B) (i j : ℕ) : Prop :=
  b j ∈ T ∧ ∃ n, walk R ρ T b i n (ρ (b j))

/-- Count distinct vertex values, with every reachable entry accounted for. -/
def rooted (R : A → A → Prop) (ρ : B → A) (T : Set B) (b : ℕ → B) (i k : ℕ) : Prop :=
  b i ∈ T ∧ ∃ u : Fin k → ℕ, (∀ a, reached R ρ T b i (u a)) ∧
    (∀ a c, ρ (b (u a)) = ρ (b (u c)) → a = c) ∧
    ∀ j, reached R ρ T b i j → ∃ a, ρ (b (u a)) = ρ (b j)

variable {R : A → A → Prop} {ρ : B → A} {T : Set B} {b : ℕ → B} {i k : ℕ}

theorem component_iff (hi : b i ∈ T) (x : A) :
    x ∈ component R (listed ρ T b) (ρ (b i)) ↔
      x ∈ listed ρ T b ∧ ∃ n, walk R ρ T b i n x := by
  constructor
  · intro h
    change ReflTransGen (fun y z => y ∈ listed ρ T b ∧ z ∈ listed ρ T b ∧ R y z) _ x at h
    induction h with
    | refl => exact ⟨⟨i,hi,rfl⟩,0,rfl⟩
    | tail _ step ih =>
      obtain ⟨⟨j,hj,rfl⟩,n,hn⟩ := ih
      exact ⟨step.2.1,n+1,j,hj,hn,step.2.2⟩
  · rintro ⟨hx,n,hw⟩
    induction n generalizing x with
    | zero =>
      change ρ (b i) = x at hw
      subst x
      exact ReflTransGen.refl
    | succ n ih =>
      obtain ⟨j,hj,hw,r⟩ := hw
      have hj' : ρ (b j) ∈ listed ρ T b := ⟨j,hj,rfl⟩
      exact ReflTransGen.tail (ih _ hj' hw) ⟨hj',hx,r⟩

theorem component_list (hi : b i ∈ T) (x : A) :
    x ∈ component R (listed ρ T b) (ρ (b i)) ↔
      ∃ j, reached R ρ T b i j ∧ ρ (b j) = x := by
  rw [component_iff hi]
  constructor
  · rintro ⟨⟨j,hj,rfl⟩,w⟩
    exact ⟨j,⟨hj,w⟩,rfl⟩
  · rintro ⟨j,⟨hj,w⟩,rfl⟩
    exact ⟨⟨j,hj,rfl⟩,w⟩

theorem rooted_iff :
    rooted R ρ T b i k ↔ b i ∈ T ∧
      Nonempty (Fin k ≃ ↥(component R (listed ρ T b) (ρ (b i)))) := by
  constructor
  · rintro ⟨hi,u,hu,inj,sur⟩
    let g (a : Fin k) : component R (listed ρ T b) (ρ (b i)) :=
      ⟨ρ (b (u a)), (component_list hi _).mpr ⟨u a,hu a,rfl⟩⟩
    refine ⟨hi,⟨Equiv.ofBijective g ⟨fun a c e => inj a c (congrArg Subtype.val e),?_⟩⟩⟩
    rintro ⟨x,hx⟩
    obtain ⟨j,hj,rfl⟩ := (component_list hi x).mp hx
    obtain ⟨a,ha⟩ := sur j hj
    exact ⟨a,Subtype.ext ha⟩
  · rintro ⟨hi,⟨e⟩⟩
    choose u hu eu using fun a => (component_list hi _).mp (e a).property
    refine ⟨hi,u,hu,fun a c h => e.injective (Subtype.ext ?_),?_⟩
    · exact (eu a).symm.trans (h.trans (eu c))
    · intro j hj
      have hm : ρ (b j) ∈ component R (listed ρ T b) (ρ (b i)) :=
        (component_list hi _).mpr ⟨j,hj,rfl⟩
      obtain ⟨a,ha⟩ := e.surjective ⟨_,hm⟩
      exact ⟨a,(eu a).trans (congrArg Subtype.val ha)⟩

theorem size_iff_rooted : HasSize R (listed ρ T b) k ↔ ∃ i, rooted R ρ T b i k := by
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,eq⟩
    exact ⟨i,rooted_iff.mpr ⟨hi,eq⟩⟩
  · rintro ⟨i,h⟩
    obtain ⟨hi,eq⟩ := rooted_iff.mp h
    exact ⟨_,⟨i,hi,rfl⟩,eq⟩

end InvariantsUniversality.CountArity
