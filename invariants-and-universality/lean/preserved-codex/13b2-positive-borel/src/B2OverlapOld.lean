import B2OverlapGraph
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

theorem pairedLevel.old (ι : Inclusion V N₀) {n a b f k : N₀.obj}
    (p : pairedLevel N₀ n a b f k (ι.j z)) :
    ∃ n' a' b' f' k', pairedLevel V n' a' b' f' k' z ∧
      ι.j n' = n ∧ ι.j a' = a ∧ ι.j b' = b ∧ ι.j f' = f ∧ ι.j k' = k := by
  obtain ⟨u,v,rfl,r,s⟩ := checked_word_pair ι p.eq
  obtain ⟨n',c,rfl,rfl,t⟩ := checked_word_pair ι r
  obtain ⟨a',d,rfl,rfl,l⟩ := checked_word_pair ι t
  obtain ⟨b',f',rfl,rfl,rfl⟩ := checked_word_pair ι l
  obtain ⟨m,y,rfl,i,j⟩ := checked_word_pair ι s
  obtain ⟨h,x,rfl,i',j'⟩ := checked_word_pair ι j
  obtain ⟨o,k',rfl,e,rfl⟩ := checked_word_pair ι j'
  obtain rfl := ι.inj _ _ i
  obtain rfl := ι.inj _ _ i'
  obtain rfl := ι.inj _ _ e
  exact ⟨_,_,_,_,_,pairedLevel.make V m h o f' k',rfl,rfl,rfl,rfl,rfl⟩

theorem checked_map_return (ι : Inclusion V N₀)
    (m : N₀.Map (ι.j f) (ι.j X) (ι.j Y)) : V.Map f X Y := by
  refine function_on.mp ⟨?_,?_,?_⟩
  · intro z w
    obtain ⟨u,v,l,r,t⟩ := (function_on.mpr m).1 _ ((ι.mem _ _).mpr w)
    obtain ⟨i,l₀,rfl⟩ := (ι.members _ _).mp l
    obtain ⟨k,r₀,rfl⟩ := (ι.members _ _).mp r
    exact ⟨_,_,l₀,r₀,ι.inj _ _ (t.trans (ι.ordered _ _).symm)⟩
  · intro i u
    obtain ⟨r,t⟩ := m.2 _ ((ι.mem _ _).mpr u)
    obtain ⟨j,_,e⟩ := (ι.members _ _).mp r
    exact ⟨j,(ι.graph _ _ _).mp (e.symm ▸ t)⟩
  intro i x y a b
  exact ι.inj _ _ ((map_at m ((ι.graph _ _ _).mpr a)).symm.trans
    (map_at m ((ι.graph _ _ _).mpr b)))

end IU13B2.Dyadic.InternalTree.Loom
