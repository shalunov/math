import IU4102MatchRealize
import IU4102NativeParentMarks
import IU4102NativeFixedStrip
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
variable {u₃ s s₀ s₁ s₂ i₀ j₃ a₃ b₃ d₃ V₂ V₃ V₄ G₄ H₃ Z₀ Z₁ Z₂ Z₃ N₀ N₁ N₂ N₃ R₀ R₁ R₂ M₀ M₁ M₂ : V}


def LimitFit (k b S U D Z : V) : Prop :=
  ∀ m x p q n, row S k m → rel U k m x → x ∈ b → rel D k m p → rel Z k x q →
    n ∈ b → lim k → ∀ v, val p n v ↔ val q n v

def limitFitF (k b S U D Z : Nat) : F :=
  (.all (.all (.all (.all (.all (.imp (rowF (S+5) (k+5) 4)
    (.imp (relF (U+5) (k+5) 4 3)
    (.imp (.mem 3 (b+5))
    (.imp (relF (D+5) (k+5) 4 2)
    (.imp (relF (Z+5) (k+5) 3 1)
    (.imp (.mem 0 (b+5))
    (.imp (limF (k+5)) (.all (iffF (valF 3 1 0) (valF 2 1 0)))))))))))))))

theorem limitFitS (ρ : Nat → V) (k b S U D Z : Nat) :
    sat (limitFitF k b S U D Z) ρ ↔ LimitFit (ρ k) (ρ b) (ρ S) (ρ U) (ρ D) (ρ Z) := by
  simp only [limitFitF,LimitFit,sat,rowS,relS,iffS,limS,valS,push]

def fixesBelowF (U k : Nat) : F := .all (.all (.all (.imp (.mem 2 (k+3))
  (.imp (relF (U+3) 2 1 0) (.eq 1 0)))))

theorem fixesBelowS (ρ : Nat → V) (U k : Nat) :
    sat (fixesBelowF U k) ρ ↔ FixesBelow (ρ U) (ρ k) := by
  simp only [fixesBelowF,FixesBelow,sat,relS,push]

def RelativeStripFit (k i j b S U D Z : V) : Prop :=
  StripFit k i j b S U D Z ∧ LimitFit k b S U D Z ∧ FixesBelow U k

def relativeStripFitF (k i j b S U D Z : Nat) : F :=
  both (stripFitF k i j b S U D Z) (both (limitFitF k b S U D Z) (fixesBelowF U k))

theorem relativeStripFitS (ρ : Nat → V) (k i j b S U D Z : Nat) :
    sat (relativeStripFitF k i j b S U D Z) ρ ↔
      RelativeStripFit (ρ k) (ρ i) (ρ j) (ρ b) (ρ S) (ρ U) (ρ D) (ρ Z) := by
  simp only [relativeStripFitF,RelativeStripFit,andS,stripFitS,limitFitS,fixesBelowS]

theorem RelativeStripFit.fill (H : ZF V) (hw : omega w) (bw : b ∈ w)
    (marks : MarkBank w a L W S) (per : TreeAction w a L W U)
    (fit : RelativeStripFit k i j b S U D Z) (r : V)
    (next : ∀ T R t, MarkBank w a L W T → TreeAction w a L W R → RelativeStripFit k i j b T R D Z →
      t ∈ w → ¬ MarkedTarget T R r t →
      ∃ T' R', Grows w a L W T R T' R' ∧ RelativeStripFit k i j b T' R' D Z ∧ MarkedTarget T' R' r t) :
    ∃ T R, Grows w a L W S U T R ∧ RelativeStripFit k i j b T R D Z ∧ MarksThrough T R r b := by
  exact fillTargets H hw marks per r bw (fun T R => RelativeStripFit k i j b T R D Z)
    (relativeStripFitF 10 11 12 13 1 0 14 15) (push k (push i (push j (push b (push D (fun _ => Z))))))
    (by intros; simp only [relativeStripFitS,push]) fit next

theorem RelativeStripFit.fromMarks (ki : succ k i) (ij : succ i j)
    (per : TreeAction w a L W U) (fix : FixesBelow U k) (raw' : RawAddressData w a Z)
    (payloads : MarkedPayloads S U D k Z) (links : MarkedLinks e S U d D Z)
    (ei : ∃ r, val e i r ∧ r ∈ d) (ej : j ∈ a → ∃ r, val e j r ∧ r ∈ d) (b : V) :
    RelativeStripFit k i j b S U D Z := by
  refine ⟨StripFit.fromMarks ki ij per raw' payloads links ei ej b,?_,fix⟩
  intro m x p q n sm mx _ mp xq _ _ v
  cases raw'.cellUnique (payloads _ _ _ sm mx mp) xq
  exact Iff.rfl

theorem LimitFit.extend (att : Attachment w a L W S U T U' r m t)
    (fit : LimitFit k b S U D Z)
    (hit : r = k → ∀ p q n, rel D k m p → rel Z k t q → n ∈ b →
      lim k → ∀ v, val p n v ↔ val q n v) : LimitFit k b T U' D Z := by
  intro n x p q j all' nx xb np xq jb lk v
  rcases (att.entries k n).mp all' with sn|⟨kr,nm⟩
  · obtain ⟨x',nx'⟩ := att.old.defined (att.grows.2.1.types nx).1 (att.grows.2.1.types nx).2.1
    cases att.grows.2.1.single (att.grows.2.2.2 _ _ _ sn nx') nx
    exact fit _ _ _ _ _ sn nx' xb np xq jb lk v
  subst r; subst n
  cases att.grows.2.1.single att.hits nx
  exact hit rfl _ _ _ np xq jb lk v

theorem RelativeStripFit.changeParents (H : ZF V) (ok : ord k) (ki : succ k i) (ij : succ i j)
    (same : ∀ r m, r ∉ k → (row S r m ↔ row T r m))
    (fix : RelativeStripFit k i j b S U D Z) : RelativeStripFit k i j b T U D Z := by
  have nk : k ∉ k := noSelfMem H k
  have ni : i ∉ k := fun h => nk (ok.1 i h k (succMem ki))
  have nj : j ∉ k := fun h => ni (ok.1 j h i (succMem ij))
  refine ⟨⟨?_,?_,?_⟩,?_,fix.2.2⟩
  · intro m x p q n tm
    exact fix.1.1 m x p q n ((same _ _ nk).mpr tm)
  · intro m n x y tm tn
    exact fix.1.2.1 m n x y ((same _ _ ni).mpr tm) ((same _ _ nk).mpr tn)
  · intro m n x y tm tn
    exact fix.1.2.2 m n x y ((same _ _ nj).mpr tm) ((same _ _ ni).mpr tn)
  intro m x p q n tm
  exact fix.2.1 m x p q n ((same _ _ nk).mpr tm)

#print axioms RelativeStripFit.fill
end IU4102.Native
