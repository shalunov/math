import B2OverlapChoice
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

theorem common_play (h : V.Product T U P)
    (t : ordinalProjection V γ T x y) (u : ordinalProjection V γ U x y) :
    ∃ w, V.Map w V.omega P ∧
      (∀ n, V.mem n V.omega → overlapStep V V.omega γ (V.app w n) (V.app w (V.succ n))) ∧
      ∃ a b f g, pairedLevel V V.empty a b f g (V.app w V.empty) := by
  obtain ⟨F,m,s⟩ := t
  obtain ⟨G,m',s'⟩ := u
  obtain ⟨R,r⟩ := V.relate V.omega P (push γ (push x (push y (push F (V.env G)))))
    (fun e => simultaneousRow V (e 2) (e 3) (e 4) (e 5) (e 6) (e 0) (e 1))
    (by unfold simultaneousRow pairedLevel takeBits FunctionOn IU16410.Sets.sub; int16410)
  have possible (n) (i : V.mem n V.omega) : ∃ p, V.mem p P ∧ simultaneousRow V γ x y F G n p := by
    obtain ⟨f,j,v,a,b,_,_,_,k,l,rfl,rfl,rfl,z⟩ := s _ i
    obtain ⟨g,j',v',c,d,_,_,_,k',l',rfl,rfl,rfl,z'⟩ := s' _ i
    obtain rfl := V.laws.ext a c (fun i => (k i).trans (k' i).symm)
    obtain rfl := V.laws.ext b d (fun i => (l i).trans (l' i).symm)
    exact ⟨_,(h _).mpr ⟨_,_,z,z',rfl⟩,_,_,_,_,pairedLevel.make _ _ _ _ _ _,k,l,
      function_on.mpr j,function_on.mpr j',v,v'⟩
  obtain ⟨w,e,p⟩ := select r possible
  refine ⟨w,e,fun n i => simultaneousRow.step (p _ i)
    (p _ (V.laws.infinity.1.2 _ i)) i m m',?_⟩
  obtain ⟨_,_,_,_,a,_⟩ := p _ V.laws.infinity.1.1
  exact ⟨_,_,_,_,a⟩

end IU13B2.Dyadic.InternalTree.Loom
