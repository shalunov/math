import B2RawScreen
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}

theorem raw_three (d : Grid V π) (a : V.mem x (C V)) (b : V.mem y (C V))
    (c : V.mem z (C V)) :
    ∃ t, V.mem t (C V) ∧ rawInputs V π x y t ∧ rawRow V π t V.two z := by
  have e := V.laws.infinity.1.1
  have o := V.laws.infinity.1.2 _ e
  have k := V.laws.infinity.1.2 _ o
  obtain ⟨_,w,p,_⟩ := raw_write d e a (digit_is_real e)
  obtain ⟨_,l,q,v⟩ := raw_write d o b w
  obtain ⟨t,m,r,s⟩ := raw_write d k c l
  exact ⟨t,m,⟨s.other d (zero_ne_two _) (v.other d (zero_ne_one _) p),
    s.other d (one_ne_two _) q⟩,r⟩

theorem raw_three_else (V : ZFCModel.{0}) :
    V.mem (V.succ V.two) V.omega ∧ V.empty ≠ V.succ V.two ∧
    V.one ≠ V.succ V.two ∧ V.two ≠ V.succ V.two := by
  have k : V.mem V.two V.omega := V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
  have l : V.mem V.empty V.one := (V.mem_succ _ _).mpr (.inr rfl)
  have o : V.mem V.one V.two := (V.mem_succ _ _).mpr (.inr rfl)
  have t : V.mem V.two (V.succ V.two) := (V.mem_succ _ _).mpr (.inr rfl)
  have r : V.mem V.empty (V.succ V.two) :=
    (V.mem_succ _ _).mpr (.inl ((V.mem_succ _ _).mpr (.inl l)))
  have s : V.mem V.one (V.succ V.two) := (V.mem_succ _ _).mpr (.inl o)
  exact ⟨V.laws.infinity.1.2 _ k,fun e => not_self (e ▸ r),fun e => not_self (e ▸ s),
    fun e => not_self (Eq.mp (congrArg (V.mem V.two) e.symm) t)⟩

def rawScreen (V : ZFCModel.{0}) (π t S : V.obj) (P : V.obj → V.obj → Prop) :=
  BorelC V S ∧ ∀ x y, V.mem x (C V) → V.mem y (C V) →
    (P x y ↔ ∃ a, V.mem a (C V) ∧ rawInputs V π x y a ∧
      ∀ b, V.mem b (C V) → avoidRow V π t a b → V.mem b S)

theorem fourMatrix.screen {p : V.obj → V.obj → Prop} (s : fourMatrix V p) (d : Grid V π) :
    ∃ S, rawScreen V π (V.succ V.two) S p := by
  obtain ⟨q,r,m⟩ := s
  obtain ⟨e,l,u,v⟩ := raw_three_else V
  have j := V.laws.infinity.1.1
  have k := V.laws.infinity.1.2 _ j
  obtain ⟨A,m₀,d₀⟩ := chart_row d j
  obtain ⟨B,m₁,d₁⟩ := chart_row d k
  obtain ⟨D,m₂,d₂⟩ := chart_row d (V.laws.infinity.1.2 _ k)
  obtain ⟨F,m₃,d₃⟩ := chart_row d e
  obtain ⟨S,h,z⟩ := r _ _ _ _ m₀ m₁ m₂ m₃
  refine ⟨_,h,?_⟩
  intro x y i o
  rw [m x y i o]
  have fact (a b z₀) (ab : V.mem b (C V)) (t : rawInputs V π x y a)
      (n : rawRow V π a V.two z₀) (w : avoidRow V π (V.succ V.two) a b) :
      V.mem b S ↔ q x y z₀ (V.app F b) := by
    rw [z _ ab]
    dsimp only
    rw [rawRow.same (d₀ _ ab) (w.other d l t.1),
      rawRow.same (d₁ _ ab) (w.other d u t.2),rawRow.same (d₂ _ ab) (w.other d v n)]
  constructor
  · rintro ⟨z₀,g,t⟩
    obtain ⟨a,ar,ax,n⟩ := raw_three d i o g
    exact ⟨_,ar,ax,fun b k w => (fact _ _ _ k ax n w).mpr (t _ (m₃.1.2 _ k).1)⟩
  rintro ⟨a,ar,ax,g⟩
  refine ⟨_,(m₂.1.2 _ ar).1,?_⟩
  intro w wr
  obtain ⟨b,br,bw,c⟩ := raw_write d e wr ar
  have t := (fact _ _ _ br ax (d₂ _ ar) c).mp (g _ br c)
  rw [rawRow.same (d₃ _ br) bw] at t
  exact t

end IU13B2.Dyadic.InternalTree.Loom
