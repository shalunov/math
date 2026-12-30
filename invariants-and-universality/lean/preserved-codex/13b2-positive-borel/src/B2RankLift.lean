import B2RankLevels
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

theorem rank_tag (ι : Inclusion V N₀) : ι.j (taggedWord V n x y W) =
    taggedWord N₀ (ι.j n) (ι.j x) (ι.j y) (ι.j W) := by
  simp only [taggedWord,ι.ordered]

theorem rankTree.image (ι : Inclusion V N₀) (r : rankTree V π γ κ K J A D T) :
    rankTree N₀ (ι.j π) (ι.j γ) (ι.j κ) (ι.j K) (ι.j J) (ι.j A) (ι.j D) (ι.j T) := by
  intro z
  constructor
  · intro h
    obtain ⟨v,m,rfl⟩ := (ι.members _ _).mp h
    obtain ⟨n,x,y,w,rfl,l⟩ := (r _).mp m
    exact ⟨_,_,_,_,rank_tag ι,(rank_level ι).mpr l⟩
  rintro ⟨n,x,y,w,rfl,l⟩
  have p := l.1
  rw [← ι.natural] at p
  obtain ⟨j,q,rfl⟩ := (ι.members _ _).mp p
  obtain ⟨a,_,rfl⟩ := old_word ι q l.2.1
  obtain ⟨b,_,rfl⟩ := old_word ι q l.2.2.1
  obtain ⟨f,_,rfl⟩ := rank_old_map ι q l.2.2.2.1
  rw [← rank_tag ι,ι.mem]
  exact r.entry.mpr ((rank_level ι).mp l)

theorem rankTree.receiving (ι : Inclusion V N₀) (r : rankTree V π γ κ K J A D T)
    (d : Grid V π) (b : letterBank V γ κ A D)
    {x y : N₀.obj} (h : real N₀ x) (k : real N₀ y) :
    ordinalProjection N₀ (ι.j γ) (ι.j T) x y ↔
      rankReads N₀ (ι.j π) (ι.j K) (ι.j J) (ι.j κ) x y :=
  (r.image ι).projection (rank_grid ι d) (b.image ι) h k

end IU13B2.Dyadic.InternalTree.Loom
