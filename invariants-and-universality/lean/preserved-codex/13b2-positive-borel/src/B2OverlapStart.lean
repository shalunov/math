import B2OverlapLift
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

def commonRun (V : ZFCModel.{0}) (P J b : V.obj) :=
  Branch V P J b ∧ ∃ a c f g, pairedLevel V V.empty a c f g (V.app b V.empty)

theorem overlapGraph.restore (d : overlapGraph V γ T U P J) (ι : Inclusion V N₀)
    {x y : N₀.obj}
    (t : ordinalProjection N₀ (ι.j γ) (ι.j T) x y)
    (u : ordinalProjection N₀ (ι.j γ) (ι.j U) x y) : ∃ b, commonRun V P J b := by
  obtain ⟨w,m,q,_,_,_,_,a⟩ := common_play (lift_product ι d.nodes) t u
  obtain ⟨b,r,s⟩ := d.reflects ι m q
  rw [←s] at a
  obtain ⟨n,_,_,_,_,l,p,_⟩ := pairedLevel.old ι a
  obtain rfl := ι.inj n V.empty (p.trans (lift_empty ι).symm)
  exact ⟨b,r,_,_,_,_,l⟩

theorem commonRun.atLevel (b : commonRun V P J f) (d : overlapGraph V γ T U P J)
    (i : V.mem n V.omega) : ∃ a c g h, pairedLevel V n a c g h (V.app f n) := by
  have ok : ∀ n, V.mem n V.omega → ∃ p a c g h, V.atPair f n p ∧ pairedLevel V n a c g h p := by
    obtain ⟨_,_,_,_,l⟩ := b.2
    refine V.induct (V.env f)
      (fun s => ∃ p a c g h, V.atPair (s 1) (s 0) p ∧ pairedLevel V (s 0) a c g h p)
      (by unfold pairedLevel; int16410) ⟨_,_,_,_,_,(b.1.1.2 _ V.laws.infinity.1.1).2,l⟩ ?_
    rintro j k ⟨p,a,c,g,h,v,w⟩
    change V.atPair f j p at v
    change pairedLevel V j a c g h p at w
    have s := V.laws.infinity.1.2 _ k
    obtain ⟨_,_,_,_,_,m,_,_,_,_,e,r,_,z,_⟩ :=
      (d.steps _ _ (b.1.1.2 _ k).1 (b.1.1.2 _ s).1).mp (b.1.2 _ k)
    rw [map_at b.1.1 v] at e
    rw [(e.unique w).1] at z
    have me := V.laws.ext m (V.succ j) (fun x => (z x).trans (V.mem_succ j x).symm)
    rw [me] at r
    exact ⟨_,_,_,_,_,(b.1.1.2 _ s).2,r⟩
  obtain ⟨_,_,_,_,_,v,w⟩ := ok _ i
  rw [map_at b.1.1 v]
  exact ⟨_,_,_,_,w⟩

end IU13B2.Dyadic.InternalTree.Loom
