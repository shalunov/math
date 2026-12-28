import TreeUniversal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open IU11121.Forcing IU11121.Extension IU11121.Forcing.Syntax
namespace SyntaxAll

def FunctionOn (M : ZFCModel.{0}) (f A B : M.obj) :=
  (∀ t, M.mem t f → ∃ x y, M.mem x A ∧ M.mem y B ∧ t = M.ordered x y) ∧
  (∀ x, M.mem x A → ∃ y, M.atPair f x y) ∧
  (∀ x y z, M.atPair f x y → M.atPair f x z → y = z)

theorem function_on : FunctionOn V f A B ↔ V.Map f A B := by
  constructor
  · rintro ⟨h,p,q⟩
    constructor
    · intro t m
      obtain ⟨x,y,k,_,rfl⟩ := h t m
      have d := V.laws.application _ _ _ m (fun _ e => q _ _ _ e m)
      exact ⟨_,k,congrArg (V.ordered x) d.symm⟩
    intro x k
    obtain ⟨y,l⟩ := p _ k
    obtain ⟨_,_,_,u,e⟩ := h _ l
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    rw [V.laws.application _ _ _ l (fun _ e => q _ _ _ e l)]
    exact ⟨u,l⟩
  intro g
  refine ⟨?_,fun _ e => ⟨_,(g.2 _ e).2⟩,fun _ _ _ l r => (map_at g l).symm.trans (map_at g r)⟩
  intro t a
  obtain ⟨_,m,rfl⟩ := g.1 _ a
  exact ⟨_,_,m,(g.2 _ m).1,rfl⟩

def Embeds (M : ZFCModel.{0}) (f A B : M.obj) :=
  FunctionOn M f A B ∧ ∀ x y z, M.atPair f x z → M.atPair f y z → x = y

theorem embeds : Embeds V f A B ↔ V.Map f A B ∧ V.InjOn f A := by
  unfold Embeds
  rw [function_on]
  apply and_congr_right
  intro g
  constructor
  · intro k x y a b e
    have p := (g.2 _ a).2
    rw [e] at p
    exact k _ _ _ p (g.2 y b).2
  intro k x y z a b
  exact k _ _ (pair_domain g a).1 (pair_domain g b).1 ((map_at g a).trans (map_at g b).symm)

theorem embF (f a b : Nat) : Uniform (fun M s => Embeds M (s f) (s a) (s b)) := by
  unfold Embeds FunctionOn
  packetFO

theorem cardF (a b : Nat) : Uniform (fun M s => M.AtMost (s a) (s b)) := by
  apply change (P₀ := fun M s => ∃ f, Embeds M f (s a) (s b))
  · apply exF; apply embF
  exact fun _ _ => exists_congr fun _ => embeds

theorem equiF (a b : Nat) : Uniform (fun M s => M.Equinum (s a) (s b)) := by
  apply change (P₀ := fun M s => ∃ f, Embeds M f (s a) (s b) ∧
    ∀ z, M.mem z (s b) → ∃ x, M.atPair f x z)
  · apply exF; apply con; apply embF; packetFO
  intro M s
  apply exists_congr
  intro f
  rw [embeds,and_assoc]
  refine and_congr_right fun g => and_congr_right fun _ => ?_
  constructor
  · intro h y a
    obtain ⟨_,l⟩ := h _ a
    exact ⟨_,(pair_domain g l).1,map_at g l⟩
  intro h y a
  obtain ⟨_,i,rfl⟩ := h _ a
  exact ⟨_,(g.2 _ i).2⟩
end SyntaxAll

end IU13B2.Dyadic.InternalTree
