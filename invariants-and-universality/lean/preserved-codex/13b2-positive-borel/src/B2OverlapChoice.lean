import B2OverlapReturn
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

def simultaneousRow (V : ZFCModel.{0}) (γ x y F G n p : V.obj) :=
  ∃ a b f g, pairedLevel V n a b f g p ∧ takeBits V x n a ∧ takeBits V y n b ∧
    FunctionOn V f n γ ∧ FunctionOn V g n γ ∧ V.sub f F ∧ V.sub g G

theorem simultaneousRow.step
    (p : simultaneousRow V γ x y F G n p₁)
    (q : simultaneousRow V γ x y F G (V.succ n) p₂) (w : V.mem n V.omega)
    (m : V.Map F V.omega γ) (h : V.Map G V.omega γ) :
    overlapStep V V.omega γ p₁ p₂ := by
  obtain ⟨_,_,_,_,s,u,v,a,b,c,d⟩ := p
  obtain ⟨_,_,_,_,t,r,l,a',b',c',d'⟩ := q
  have bits {x y z} (p : takeBits V x n y) (q : takeBits V x (V.succ n) z) :
      takeBits V z n y := by
    intro i
    rw [p,q]
    exact ⟨fun k => ⟨k.1,(V.mem_succ _ _).mpr (.inl k.1),k.2⟩,fun k => ⟨k.1,k.2.2⟩⟩
  have sub {f F g} (M : V.Map F V.omega γ) (a : FunctionOn V f n γ)
      (b : FunctionOn V g (V.succ n) γ) (c : V.sub f F) (d : V.sub g F) :
      V.sub f g := by
    intro z j
    obtain ⟨i,k,rfl⟩ := (function_on.mp a).1 _ j
    have p := ((function_on.mp b).2 i ((V.mem_succ _ _).mpr (.inl k))).2
    rw [← map_at M (c _ j), map_at M (d _ p)]
    exact p
  exact ⟨_,_,_,_,_,_,_,_,_,_,s,t,w,fun i => V.mem_succ n i,
    fun _ k => ((u _).mp k).1,fun _ k => ((v _).mp k).1,a,b,bits u r,bits v l,
    sub m a a' c c',sub h b b' d d'⟩

end IU13B2.Dyadic.InternalTree.Loom
