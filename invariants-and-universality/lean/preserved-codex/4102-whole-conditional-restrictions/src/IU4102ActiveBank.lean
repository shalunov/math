import IU4102DisplacedColumns
import IU4102NativeParentGap
import IU4102JointBanks
import IU4102FirstFreeMap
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

theorem SlotBank.patchOne (H : ZF V) (perm : SlotBank w a U)
    (okay : i ∈ a → SlotPermutation w g) :
    ∃ T, SlotBank w a T ∧ (i ∈ a → val T i g) ∧
      ∀ r, r ≠ i → ∀ m n, rel T r m n ↔ rel U r m n := by
  obtain ⟨T,prep⟩ := changeAtExists H (retype perm.family (fun _ _ _ => trivial)) i g
  have ch := (prep T).mpr rfl
  refine ⟨T,⟨retype ch.1 ?_⟩,fun ia => (ch.2 _ _).mpr ⟨ia,.inl ⟨rfl,rfl⟩⟩,?_⟩
  · intro r f rf
    obtain ⟨ra,case'⟩ := (ch.2 _ _).mp rf
    rcases case' with ⟨rfl,rfl⟩|⟨_,old⟩
    · exact okay ra
    exact (typed perm.family old).2
  intro r ne m n
  apply relReplace
  intro f
  exact ⟨fun h => (((ch.2 _ _).mp h).2.resolve_left fun bad => ne bad.1).2,
    fun h => (ch.2 _ _).mpr ⟨(typed perm.family h).1,.inr ⟨ne,h⟩⟩⟩

def FitsBank (w a L W r U g : V) : Prop :=
  r ∈ a → SlotPermutation w g ∧ ∀ m n h, val g m n → rel U r m h → Siblings w a L W r h n

def SoundBelow (w a L W l U : V) : Prop :=
  ∀ i j k m r s, i ∈ l → rel U i k m → rel U j r s →
    (PhysicalParent w a L W i k j r ↔ PhysicalParent w a L W i m j s)

theorem SlotBank.readRel (perm : SlotBank w a U) (ig : val U i g) (m n : V) :
    rel U i m n ↔ val g m n :=
  ⟨fun ⟨_,ih,hn⟩ => unique perm.family ih ig ▸ hn,fun h => ⟨g,ig,h⟩⟩

theorem TreeAction.patchThree (H : ZF V) (trees : AddressTrees w a L W)
    (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x)
    (ki : succ k i) (ij : succ i j) (jl : succ j l) (ka : k ∈ a)
    (per : TreeAction w a L W U) (one : FitsBank w a L W k U f)
    (two : FitsBank w a L W i U g) (three : FitsBank w a L W j U h) :
    ∃ T, SlotBank w a T ∧ SoundBelow w a L W l T ∧ BankBelow T U k ∧
      (∀ m n, rel T k m n → val f m n) ∧
      (∀ m n, rel T i m n → val g m n) ∧
      (∀ m n, rel T j m n → val h m n) := by
  obtain ⟨R,pr,vf,rest⟩ := per.patchOne H (fun ka => (one ka).1)
  obtain ⟨S,ps,vg,away⟩ := pr.patchOne H (fun ia => (two ia).1)
  obtain ⟨T,pt,vh,other⟩ := ps.patchOne H (fun ja => (three ja).1)
  have kn : k ≠ i := by intro eq; subst i; exact noSelfMem H _ (succMem ki)
  have in' : i ≠ j := by intro eq; subst j; exact noSelfMem H _ (succMem ij)
  have kj : k ≠ j := by intro eq; subst j; exact asymm H (succMem ki) (succMem ij)
  have first (m n : V) (mn : rel T k m n) : val f m n :=
    (pr.readRel (vf ka) m n).mp ((away k kn m n).mp ((other k kj m n).mp mn))
  have second (m n : V) (mn : rel T i m n) : val g m n :=
    (ps.readRel (vg (pt.types mn).1) m n).mp ((other i in' m n).mp mn)
  have third (m n : V) (mn : rel T j m n) : val h m n :=
    (pt.readRel (vh (pt.types mn).1) m n).mp mn
  have under : BankBelow T U k := by
    intro r rk m n
    have nr : r ≠ k := fun eq => noSelfMem H _ (eq ▸ rk)
    have ni : r ≠ i := fun eq => asymm H (succMem ki) (eq ▸ rk)
    have nj : r ≠ j := fun eq => asymm H ((ij k).mpr (.inl (succMem ki))) (eq ▸ rk)
    exact (other _ nj m n).trans ((away _ ni m n).trans (rest _ nr m n))
  refine ⟨T,pt,?_,under,first,second,third⟩
  intro r b m n u v rl mn uv
  have ra := (pt.types mn).1
  by_cases rk : r ∈ k
  · by_cases br : b ∈ r
    · have bk := (ordMember trees.height ka).1 _ rk _ br
      exact per.parent _ _ _ _ _ _ ((under _ rk _ _).mp mn) ((under _ bk _ _).mp uv)
    exact iff_of_false (fun p => br (trees.parentType p).1) (fun p => br (trees.parentType p).1)
  have active : r = k ∨ r = i ∨ r = j := by
    rcases (jl r).mp rl with rj|rfl
    · rcases (ij r).mp rj with ri|rfl
      · exact .inl (((ki r).mp ri).resolve_left rk)
      exact .inr (.inl rfl)
    exact .inr (.inr rfl)
  by_cases bk : b ∈ k
  · obtain ⟨p,mp⟩ := per.defined ra (pt.types mn).2.1
    have sib : Siblings w a L W r p n := by
      rcases active with rfl|rfl|rfl
      · exact (one ra).2 m n p (first _ _ mn) mp
      · exact (two ra).2 m n p (second _ _ mn) mp
      exact (three ra).2 m n p (third _ _ mn) mp
    exact (per.parent _ _ _ _ _ _ mp ((under b bk _ _).mp uv)).trans (sib b v)
  exact iff_of_false (fun p => bk (trees.activeParentBelow H zz tr ki ij ra active p))
    (fun p => bk (trees.activeParentBelow H zz tr ki ij ra active p))

#print axioms SlotBank.patchOne
#print axioms TreeAction.patchThree
end IU4102.Native
