import IU4102AllHeightComparisons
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


def RankSlot (w I z o e i m b : V) : Prop :=
  ∃ n, val e i n ∧ FirstNumber w I z o n m b

def rankSlotF (w I z o e i m b : Nat) : F :=
  ex (both (valF (e+1) (i+1) 0) (firstNumberF (w+1) (I+1) (z+1) (o+1) 0 (m+1) (b+1)))

theorem rankSlotS (s : Nat → V) (w I z o e i m b : Nat) :
    sat (rankSlotF w I z o e i m b) s ↔
      RankSlot (s w) (s I) (s z) (s o) (s e) (s i) (s m) (s b) := by
  simp only [rankSlotF,RankSlot,exS,andS,valS,firstNumberS,push]

def RankColumns (w I z o e i f : V) : Prop :=
  maps f w w ∧ ∀ m b, val f m b ↔ m ∈ w ∧ RankSlot w I z o e i m b

def rankColumnsF (w I z o e i f : Nat) : F :=
  both (mapsF f w w) (.all (.all (iffF (valF (f+2) 1 0)
    (both (.mem 1 (w+2)) (rankSlotF (w+2) (I+2) (z+2) (o+2) (e+2) (i+2) 1 0)))))

theorem rankColumnsS (s : Nat → V) (w I z o e i f : Nat) :
    sat (rankColumnsF w I z o e i f) s ↔
      RankColumns (s w) (s I) (s z) (s o) (s e) (s i) (s f) := by
  simp only [rankColumnsF,RankColumns,andS,mapsS,sat,iffS,valS,rankSlotS,push]

theorem rankColumns (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (ge : maps e a w) (ia : i ∈ a) :
    ∃ f, maps f w w ∧ ∀ g, RankColumns w I z o e i g ↔ g = f := by
  obtain ⟨n,en⟩ := total ge ia
  obtain ⟨f,gf,read⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
    (RankSlot w I z o e i) (rankSlotF 2 3 4 5 6 7 1 0)
    (push w (push I (push z (push o (push e (fun _ => i)))))) (by intros; simp only [rankSlotS,push]) (by
      intro m mw
      obtain ⟨b,bw,key⟩ := firstNumber H hw num (typed ge en).2 mw
      refine ⟨b,bw,fun l => ⟨?_,fun eq => ⟨n,en,(key l).mpr eq⟩⟩⟩
      rintro ⟨r,er,h'⟩
      exact (key l).mp ((unique ge er en) ▸ h'))
  have cols : RankColumns w I z o e i f := ⟨gf,read⟩
  exact ⟨f,gf,fun g => ⟨fun h' => graphValUnique H h'.1 gf fun m b =>
    (h'.2 m b).trans (read m b).symm,fun eq => eq.symm ▸ cols⟩⟩

structure ColumnBank (w a I z o e N : V) : Prop where
  enumeration : maps e a w
  inject : inj e
  family : graph N (el a) (fun f => maps f w w)
  reads : ∀ i f, val N i f → RankColumns w I z o e i f

theorem columnBank (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (cnt : emb (el a) (el w)) :
    ∃ e N, ColumnBank w a I z o e N := by
  obtain ⟨e,ge,ie⟩ := cnt
  obtain ⟨N,gN,read⟩ := codedGraph (A := el a) (T := fun f => maps f w w) H ⟨a,fun _ => Iff.rfl⟩
    (RankColumns w I z o e) (rankColumnsF 2 3 4 5 6 1 0)
    (push w (push I (push z (push o (fun _ => e))))) (by intros; simp only [rankColumnsS,push])
    (fun i ia => rankColumns H hw num ge ia)
  exact ⟨e,N,ge,ie,gN,fun i f v => ((read i f).mp v).2⟩

variable (bank : ColumnBank w a I z o e N)
include bank

theorem ColumnBank.slot (ia : i ∈ a) (mw : m ∈ w) : ∃ b, rel N i m b := by
  obtain ⟨f,di⟩ := total bank.family ia
  obtain ⟨b,mb⟩ := total (bank.reads i f di).1 mw
  exact ⟨b,f,di,mb⟩

theorem ColumnBank.typeOf (mb : rel N i m b) : i ∈ a ∧ m ∈ w ∧ b ∈ w := by
  obtain ⟨f,nf,mb⟩ := mb
  exact ⟨(typed bank.family nf).1,typed (bank.reads i f nf).1 mb⟩

theorem ColumnBank.single (mb : rel N i m b) (md : rel N i m d) : b = d := by
  obtain ⟨f,nf,mb⟩ := mb
  obtain ⟨g,ng,md⟩ := md
  exact unique (bank.reads i f nf).1 mb ((unique bank.family ng nf) ▸ md)

theorem ColumnBank.distinct (num : PairNumbering w I z o)
    (mb : rel N i m b) (nb : rel N j n b) : i = j ∧ m = n := by
  obtain ⟨f,nf,mb⟩ := mb
  obtain ⟨g,ng,nb⟩ := nb
  obtain ⟨_,u,iu,_,pu,_⟩ := ((bank.reads i f nf).2 m b).mp mb
  obtain ⟨_,v,jv,_,pv,_⟩ := ((bank.reads j g ng).2 n b).mp nb
  obtain ⟨rfl,eq⟩ := num.unique b u m v n pu pv
  exact ⟨bank.inject i j _ iu jv,eq⟩


end IU4102.Native
