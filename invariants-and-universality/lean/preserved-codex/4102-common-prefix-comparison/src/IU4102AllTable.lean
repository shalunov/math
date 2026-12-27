import IU4102PhysicalTriple
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}
variable {D₀ D₁ T₀ T₁ m₀ m₁ n₀ n₁ r₀ r₁ b₀ b₁ U₂ U₃ : V}
variable {z₀ i₁ i₂ i₃ N : V}
variable {J₀ J₁ J₂ J₃ I₀ I₁ I₂ S₀ S₁ S₂ D₂ D₃ Y₀ Y₁ Y₂ Y₃ x₀ x₁ x₂ x₃
  y₀ y₁ y₂ y₃ w₀ w₁ w₂ z₁ z₂ z₃ X₀ X₁ X₂ G₀ G₁ G₂ H₂ G₃ a₀ a₁ a₂ f₀ f₁ f₂ f₃
  c₂ c₃ c₄ c₅ p₂ p₃ p₄ p₅ q₂ q₃ q₄ q₅ e₂ e₃ e₄ e₅ g₀ g₁ g₂ u₀ u₁ u₂ t₀ t₁ t₂
  h₀ h₁ h₂ j₀ j₁ j₂ l₀ l₁ l₂ k₀ k₁ k₂ m₂ n₂ b₂ d₀ d₁ d₂ r₂ : V}
variable {priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop}

def forcedVectorF (w θ F₀ t p q x k U : Nat) : F :=
  .all (iffF (.mem 0 (U+1)) (both (.mem 0 (θ+1))
    (forcedBitF (w+1) (F₀+1) (t+1) (p+1) (q+1) (x+1) (k+1) 0)))

theorem forcedVectorS (s : Nat → V) (w θ F₀ t p q x k U : Nat) :
    sat (forcedVectorF w θ F₀ t p q x k U) s ↔
      ForcedVector (s w) (s θ) (s F₀) (s t) (s p) (s q) (s x) (s k) (s U) := by
  simp only [forcedVectorF,ForcedVector,sat,iffS,andS,forcedBitS,push]

theorem forcedVectorExists (H : ZF V) (w θ F₀ t p q x k : V) :
    ∃ U : V, ∀ T, ForcedVector w θ F₀ t p q x k T ↔ T = U := by
  obtain ⟨U,read⟩ := forcedSet H w θ F₀ t p q x k
  exact ⟨U,fun T => ⟨fun test => ext H fun i => (test i).trans (read i).symm,
    fun e' => e'.symm ▸ read⟩⟩

def DepthTable (w θ F₀ t p q x U : V) : Prop :=
  fam U (el w) ∧ ∀ i r, val U i r ↔ i ∈ w ∧ ForcedVector w θ F₀ t p q x i r

def depthTableF (w θ F₀ t p q x U : Nat) : F :=
  both (rankFamF w U) (.all (.all (iffF (valF (U+2) 1 0) (both (.mem 1 (w+2))
    (forcedVectorF (w+2) (θ+2) (F₀+2) (t+2) (p+2) (q+2) (x+2) 1 0)))))

theorem depthTableS (s : Nat → V) (w θ F₀ t p q x U : Nat) :
    sat (depthTableF w θ F₀ t p q x U) s ↔
      DepthTable (s w) (s θ) (s F₀) (s t) (s p) (s q) (s x) (s U) := by
  simp only [depthTableF,DepthTable,andS,rankFamS,sat,iffS,valS,forcedVectorS,push]

theorem depthTableExists (H : ZF V) (w θ F₀ t p q x : V) :
    ∃ U : V, ∀ T, DepthTable w θ F₀ t p q x T ↔ T = U := by
  obtain ⟨U,gU,read⟩ := codedGraph (A := el w) (T := fun _ => True) H ⟨w,fun _ => Iff.rfl⟩
    (ForcedVector w θ F₀ t p q x) (forcedVectorF 2 3 4 5 6 7 8 1 0)
    (push w (push θ (push F₀ (push t (push p (push q (fun _ => x))))))) (by intros; simp only [forcedVectorS,push])
    (by
      intro l _
      obtain ⟨r,er⟩ := forcedVectorExists H w θ F₀ t p q x l
      exact ⟨r,trivial,er⟩)
  have test : DepthTable w θ F₀ t p q x U := ⟨gU,read⟩
  exact ⟨U,fun T => ⟨fun h' => graphValUnique H h'.1 gU
    fun l b => (h'.2 l b).trans (read l b).symm,fun e' => e'.symm ▸ test⟩⟩

def PointTable (w θ F₀ t Z p q U : V) : Prop :=
  fam U (el Z) ∧ ∀ i r, val U i r ↔ i ∈ Z ∧ DepthTable w θ F₀ t p q i r

def pointTableF (w θ F₀ t Z p q U : Nat) : F :=
  both (rankFamF Z U) (.all (.all (iffF (valF (U+2) 1 0) (both (.mem 1 (Z+2))
    (depthTableF (w+2) (θ+2) (F₀+2) (t+2) (p+2) (q+2) 1 0)))))

theorem pointTableS (s : Nat → V) (w θ F₀ t Z p q U : Nat) :
    sat (pointTableF w θ F₀ t Z p q U) s ↔
      PointTable (s w) (s θ) (s F₀) (s t) (s Z) (s p) (s q) (s U) := by
  simp only [pointTableF,PointTable,andS,rankFamS,sat,iffS,valS,depthTableS,push]

theorem pointTableExists (H : ZF V) (w θ F₀ t Z p q : V) :
    ∃ U : V, ∀ T, PointTable w θ F₀ t Z p q T ↔ T = U := by
  obtain ⟨U,gU,read⟩ := codedGraph (A := el Z) (T := fun _ => True) H ⟨Z,fun _ => Iff.rfl⟩
    (DepthTable w θ F₀ t p q) (depthTableF 2 3 4 5 6 7 1 0)
    (push w (push θ (push F₀ (push t (push p (fun _ => q)))))) (by intros; simp only [depthTableS,push])
    (by
      intro l _
      obtain ⟨r,er⟩ := depthTableExists H w θ F₀ t p q l
      exact ⟨r,trivial,er⟩)
  have test : PointTable w θ F₀ t Z p q U := ⟨gU,read⟩
  exact ⟨U,fun T => ⟨fun h' => graphValUnique H h'.1 gU
    fun l b => (h'.2 l b).trans (read l b).symm,fun e' => e'.symm ▸ test⟩⟩

def RightTable (w θ F₀ t Z P p U : V) : Prop :=
  fam U (el P) ∧ ∀ i r, val U i r ↔ i ∈ P ∧ PointTable w θ F₀ t Z p i r

def rightTableF (w θ F₀ t Z P p U : Nat) : F :=
  both (rankFamF P U) (.all (.all (iffF (valF (U+2) 1 0) (both (.mem 1 (P+2))
    (pointTableF (w+2) (θ+2) (F₀+2) (t+2) (Z+2) (p+2) 1 0)))))

theorem rightTableS (s : Nat → V) (w θ F₀ t Z P p U : Nat) :
    sat (rightTableF w θ F₀ t Z P p U) s ↔
      RightTable (s w) (s θ) (s F₀) (s t) (s Z) (s P) (s p) (s U) := by
  simp only [rightTableF,RightTable,andS,rankFamS,sat,iffS,valS,pointTableS,push]

theorem rightTableExists (H : ZF V) (w θ F₀ t Z P p : V) :
    ∃ U : V, ∀ T, RightTable w θ F₀ t Z P p T ↔ T = U := by
  obtain ⟨U,gU,read⟩ := codedGraph (A := el P) (T := fun _ => True) H ⟨P,fun _ => Iff.rfl⟩
    (PointTable w θ F₀ t Z p) (pointTableF 2 3 4 5 6 7 1 0)
    (push w (push θ (push F₀ (push t (push Z (fun _ => p)))))) (by intros; simp only [pointTableS,push])
    (by
      intro l _
      obtain ⟨r,er⟩ := pointTableExists H w θ F₀ t Z p l
      exact ⟨r,trivial,er⟩)
  have test : RightTable w θ F₀ t Z P p U := ⟨gU,read⟩
  exact ⟨U,fun T => ⟨fun h' => graphValUnique H h'.1 gU
    fun l b => (h'.2 l b).trans (read l b).symm,fun e' => e'.symm ▸ test⟩⟩

def AllTable (w θ F₀ t Z P U : V) : Prop :=
  fam U (el P) ∧ ∀ i r, val U i r ↔ i ∈ P ∧ RightTable w θ F₀ t Z P i r

def allTableF (w θ F₀ t Z P U : Nat) : F :=
  both (rankFamF P U) (.all (.all (iffF (valF (U+2) 1 0) (both (.mem 1 (P+2))
    (rightTableF (w+2) (θ+2) (F₀+2) (t+2) (Z+2) (P+2) 1 0)))))

theorem allTableS (s : Nat → V) (w θ F₀ t Z P U : Nat) :
    sat (allTableF w θ F₀ t Z P U) s ↔
      AllTable (s w) (s θ) (s F₀) (s t) (s Z) (s P) (s U) := by
  simp only [allTableF,AllTable,andS,rankFamS,sat,iffS,valS,rightTableS,push]

theorem allTableExists (H : ZF V) (w θ F₀ t Z P : V) :
    ∃ U : V, ∀ T, AllTable w θ F₀ t Z P T ↔ T = U := by
  obtain ⟨U,gU,read⟩ := codedGraph (A := el P) (T := fun _ => True) H ⟨P,fun _ => Iff.rfl⟩
    (RightTable w θ F₀ t Z P) (rightTableF 2 3 4 5 6 7 1 0)
    (push w (push θ (push F₀ (push t (push Z (fun _ => P)))))) (by intros; simp only [rightTableS,push])
    (by
      intro l _
      obtain ⟨r,er⟩ := rightTableExists H w θ F₀ t Z P l
      exact ⟨r,trivial,er⟩)
  have test : AllTable w θ F₀ t Z P U := ⟨gU,read⟩
  exact ⟨U,fun T => ⟨fun h' => graphValUnique H h'.1 gU
    fun l b => (h'.2 l b).trans (read l b).symm,fun e' => e'.symm ▸ test⟩⟩


end IU4102.Native
