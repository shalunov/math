import B2RelationCertificate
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
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}

def wellWindow (V : ZFCModel.{0}) (π x f n : V.obj) :=
  ∀ i j u v k, V.atPair f i u → V.atPair f j v → V.mem k n →
    Address V π i j k → V.mem k x → V.mem v u

def rightAfter (V : ZFCModel.{0}) (i j : V.obj) :=
  ∀ k, V.mem k j ↔ V.mem k i ∨ k = i

theorem rightAfter.iff : rightAfter V i j ↔ j = V.succ i :=
  ⟨fun h => V.laws.ext _ _ (fun k => (h k).trans (V.mem_succ i k).symm),
   fun e k => by rw [e,V.mem_succ]⟩

def streamWindow (V : ZFCModel.{0}) (π x f n : V.obj) :=
  ∀ i j u v k, V.atPair f i u → V.atPair f j v → V.mem k n →
    rightAfter V i j → Address V π u v k → V.mem k x

theorem relationRank.window (r : relationRank V π x f) (m : V.Map f V.omega κ)
    (s : V.sub g₁ f) (w : takeBits V x n a) : wellWindow V π a g₁ n := by
  intro i j u v k p q _ e l
  have p₀ : V.atPair f i u := s _ p
  have q₀ : V.atPair f j v := s _ q
  rw [← map_at m p₀,← map_at m q₀]
  exact r _ _ (pair_domain m p₀).1 (pair_domain m q₀).1 ⟨k,((w k).mp l).2,e⟩

theorem relationStream.window (d : Grid V π) (r : relationStream V π x f)
    (s : V.sub g₁ f) (w : takeBits V x n a) : streamWindow V π a g₁ n := by
  intro i j u v k p q t l e
  obtain rfl := rightAfter.iff.mp l
  have p₀ : V.atPair f i u := s _ p
  have q₀ : V.atPair f (V.succ i) v := s _ q
  have h := r.2 i (pair_domain r.1 p₀).1
  rw [map_at r.1 p₀,map_at r.1 q₀] at h
  exact (w.within t).mpr ((bit_at_address d e).mp h)

def often (V : ZFCModel.{0}) (p : V.obj → Prop) :=
  ∀ j, V.mem j V.omega → ∃ n, V.mem n V.omega ∧ V.mem j n ∧ p n

theorem often.pick {p q : V.obj → Prop} (h : ∀ n, V.mem n V.omega → p n ∨ q n) :
    often V p ∨ often V q := by
  by_cases s : often V p
  · exact .inl s
  right
  by_contra b
  apply s
  intro j w
  by_contra c
  apply b
  intro k v
  obtain ⟨n,r,t,u⟩ := laterWindow w v
  exact ⟨n,r,u,(h _ r).resolve_left (fun y => c ⟨n,r,t,y⟩)⟩

end IU13B2.Dyadic.InternalTree.Loom
