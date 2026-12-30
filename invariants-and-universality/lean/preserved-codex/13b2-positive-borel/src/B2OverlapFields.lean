import B2OverlapStart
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

theorem commonRun.fields (r : commonRun V P J f) (d : overlapGraph V γ T U P J)
    (i : V.mem n V.omega) (p : pairedLevel V n a b g₁ g₂ (V.app f n))
    (q : pairedLevel V (V.succ n) a₁ b₁ f₁ f₂ (V.app f (V.succ n))) :
    V.sub a n ∧ V.sub b n ∧ V.Map g₁ n γ ∧ V.Map g₂ n γ ∧
    takeBits V a₁ n a ∧ takeBits V b₁ n b ∧ V.sub g₁ f₁ ∧ V.sub g₂ f₂ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,u,v,_,_,a₀,b₀,c,h,t⟩ :=
    (d.steps _ _ (r.1.1.2 _ i).1 (r.1.1.2 _ (V.laws.infinity.1.2 _ i)).1).mp (r.1.2 _ i)
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := p.unique u
  obtain ⟨_,rfl,rfl,rfl,rfl⟩ := q.unique v
  exact ⟨a₀,b₀,function_on.mp c,function_on.mp h,t⟩

theorem commonRun.cells (r : commonRun V P J f) (d : overlapGraph V γ T U P J)
    (i : V.mem n V.omega) (p : pairedLevel V n a b g₁ g₂ (V.app f n)) :
    V.mem (taggedWord V n a b g₁) T ∧ V.mem (taggedWord V n a b g₂) U := by
  apply (product_entry d.nodes _ _).mp
  unfold IU16410.Sets.atPair
  rw [←p.eq]
  exact (r.1.1.2 _ i).1

theorem commonRun.bounds (r : commonRun V P J f) (d : overlapGraph V γ T U P J)
    (i : V.mem n V.omega) (p : pairedLevel V n a b g₁ g₂ (V.app f n)) :
    V.mem a (C V) ∧ V.mem b (C V) ∧ V.mem g₁ (entryBank V T) ∧ V.mem g₂ (entryBank V U) := by
  obtain ⟨_,_,_,_,q⟩ := r.atLevel d (V.laws.infinity.1.2 _ i)
  obtain ⟨u,v,_⟩ := r.fields d i p q
  obtain ⟨k,l⟩ := r.cells d i p
  exact ⟨(V.laws.power_spec _ _).mpr (fun _ m => V.omega_ord.1 _ i _ (u _ m)),
    (V.laws.power_spec _ _).mpr (fun _ m => V.omega_ord.1 _ i _ (v _ m)),
    twiceUnion.right (twiceUnion.right (twiceUnion.right k)),
    twiceUnion.right (twiceUnion.right (twiceUnion.right l))⟩

end IU13B2.Dyadic.InternalTree.Loom
