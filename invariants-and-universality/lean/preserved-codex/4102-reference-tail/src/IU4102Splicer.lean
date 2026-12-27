import IU4102PhysicalSplice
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


def MixEntry (w u v S x y : V) : Prop :=
  ∃ p q, val u x p ∧ val v x q ∧ FixedHead w p S q y

def mixEntryF (w u v S x y : Nat) : F :=
  ex (ex (both (valF (u+2) (x+2) 1) (both (valF (v+2) (x+2) 0)
    (fixedHeadF (w+2) 1 (S+2) 0 (y+2)))))

theorem mixEntryS (s : Nat → V) (w u v S x y : Nat) :
    sat (mixEntryF w u v S x y) s ↔
      MixEntry (s w) (s u) (s v) (s S) (s x) (s y) := by
  simp only [mixEntryF,MixEntry,exS,andS,valS,fixedHeadS,push]

structure Splicer (w u v S g : V) : Prop where
  product : StreamProduct w u v
  openMap : OpenParam w g
  read : ∀ r y, val g r y ↔ maps r w w ∧ MixEntry w u v S r y

theorem Splicer.atPair (mix : Splicer w u v S g) (rp : val u r p) (rq : val v r q) :
    val g r y ↔ FixedHead w p S q y := by
  refine (mix.read r y).trans
    ⟨?_,fun join => ⟨(typed mix.product.fst rp).1,p,q,rp,rq,join⟩⟩
  rintro ⟨_,p',q',rp',rq',join⟩
  exact (unique mix.product.fst rp' rp) ▸ (unique mix.product.snd rq' rq) ▸ join

theorem splicer (H : ZF V) (prod : StreamProduct w u v) (S : V) : ∃ g, Splicer w u v S g := by
  obtain ⟨g,gg,read⟩ := codedGraph (A := RealStream w) (T := RealStream w) H (graphSpace H w w)
    (MixEntry w u v S) (mixEntryF 2 3 4 5 1 0)
    (push w (push u (push v (fun _ => S)))) (by intros; simp only [mixEntryS,push]) (by
      intro x gx
      obtain ⟨p,xp⟩ := total prod.fst gx
      obtain ⟨q,xq⟩ := total prod.snd gx
      obtain ⟨y,gy,eq⟩ := fixedHead H (typed prod.fst xp).2 S (typed prod.snd xq).2
      refine ⟨y,gy,fun b => ⟨?_,fun e' => ⟨p,q,xp,xq,(eq b).mpr e'⟩⟩⟩
      rintro ⟨p',q',xp',xq',join⟩
      exact (eq b).mp ((unique prod.fst xp' xp) ▸ (unique prod.snd xq' xq) ▸ join))
  refine ⟨g,prod,⟨gg,?_,?_⟩,read⟩
  · intro r y k ry kw
    obtain ⟨_,p,q,rp,rq,join⟩ := (read r y).mp ry
    refine ⟨k,kw,?_⟩
    intro r' y' ry' word n b nk
    obtain ⟨_,p',q',rp',rq',join'⟩ := (read r' y').mp ry'
    obtain ⟨l,h'⟩ := (prod.prefixEq _ _ _ _ _ _ _ rp rq rp' rq' kw).mp word
    by_cases ns : n ∈ S
    · exact (join.head n b ns).symm.trans ((l n b nk).trans (join'.head n b ns))
    exact (join.tail ns b).trans ((h' n b nk).trans (join'.tail ns b).symm)
  intro r y k ry kw
  obtain ⟨_,p,q,rp,rq,join⟩ := (read r y).mp ry
  refine ⟨k,kw,?_⟩
  intro y' gy' word
  obtain ⟨p',gp',ep⟩ := fixedHead H gy' S (typed prod.fst rp).2
  obtain ⟨q',gq',eq⟩ := fixedHead H (typed prod.snd rq).2 S gy'
  have l := (ep p').mpr rfl
  have h' := (eq q').mpr rfl
  obtain ⟨t,tp,tq⟩ := prod.pair p' q' gp' gq'
  refine ⟨t,(read t y').mpr ⟨(typed prod.fst tp).1,p',q',tp,tq,gy',?_⟩,
    (prod.prefixEq _ _ _ _ _ _ _ rp rq tp tq kw).mpr ⟨?_,?_⟩⟩
  · intro n b
    by_cases ns : n ∈ S
    · exact ⟨fun nv => .inl ⟨ns,(l.head n b ns).mp nv⟩,
        fun a' => (l.head n b ns).mpr (a'.resolve_right fun z' => z'.1 ns).2⟩
    exact ⟨fun nv => .inr ⟨ns,(h'.tail ns b).mpr nv⟩,
      fun a' => (h'.tail ns b).mp (a'.resolve_left fun z' => ns z'.1).2⟩
  · intro n b nk
    by_cases ns : n ∈ S
    · exact (join.head n b ns).trans ((word n b nk).trans (l.head n b ns))
    exact (l.tail ns b).symm
  intro n b nk
  by_cases ns : n ∈ S
  · exact h'.head n b ns
  exact (join.tail ns b).symm.trans ((word n b nk).trans (h'.tail ns b).symm)


end IU4102.Native
