import B2WithRequests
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
variable {𝒥 : V.obj → Prop}
variable {p₀ : V.obj}
variable {w w' p q r₁ r₂ θ ζ₀ ζ₁ ζ₂ ω ℓ h₄ : V.obj}
variable {𝒥₀ : V.obj → Prop} {C₀ O₀ S₀ E₀ W₀ G₀ q₀ g₀ a₄ a₅ a₆ : V.obj}

variable {h k₀ t₄ η₁ η₂ t₅ G₁ : V.obj} {u' v' α' y' : N₀.obj}

variable {ℐ : V.obj → Prop} {Z₂ Z₃ Λ Γ : V.obj}

open RankSets
variable {π₀ Q₀ Y₀' T₀ : N₀.obj}

variable {V₀ E₁ E₂ o c' : V.obj}

variable {a' : actualAlphabet V δ}

variable {P' I' : a'.ext.obj}

open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {O' C' S' : V.obj}

variable {C D' s' r' b' z' h' l' k' : V.obj}

variable {Q'' J' L' Y' M' : a'.ext.obj}

structure variedSeries (a : actualAlphabet V δ) (H θ C D X J d : V.obj)
    (I L Q P U : a.ext.obj) : Prop where
  policy : movingPolicy a H θ C D X J
  pick : movingPick a X J I L
  height : lengthRead V δ (V.app a.H δ) d
  requests : a.ext.Map Q a.ext.omega (a.emb.j δ)
  covers : ∀ β, V.mem β δ → ∃ n, a.ext.mem n a.ext.omega ∧ a.ext.app Q n = a.emb.j β
  positions : a.ext.Map P a.ext.omega (a.emb.j X)
  track : a.ext.Map U a.ext.omega (a.emb.j D)
  initial : ∃ κ A x, V.mem κ C ∧ V.Card κ ∧ comparedBase V δ a.H H κ A x ∧
    a.ext.app U a.ext.empty = a.emb.j (clockCell V V.omega κ A x)
  pair : ∀ n, a.ext.mem n a.ext.omega →
    a.ext.app P n = a.ext.ordered (a.ext.app Q n) (a.ext.app U n)
  record : ∀ n, a.ext.mem n a.ext.omega →
    readChild a.ext (a.ext.app L (a.ext.app P n)) (a.ext.app U (a.ext.succ n))

theorem orderedMap (b : V.Map Q T δ) (u : V.Map U T D) (p : V.Product δ D X) :
    ∃ P, V.Map P T X ∧ ∀ n, V.mem n T → V.app P n = V.ordered (V.app Q n) (V.app U n) := by
  obtain ⟨_,z⟩ := V.relate T X (push Q (V.env U))
    (fun s => ∃ a b, V.atPair (s 2) (s 0) a ∧ V.atPair (s 3) (s 0) b ∧ s 1 = V.ordered a b)
    (by sets16410)
  obtain ⟨P,m,l⟩ := select z (fun n h =>
    ⟨_,(p _).mpr ⟨_,_,(b.2 _ h).1,(u.2 _ h).1,rfl⟩,_,_,(b.2 _ h).2,(u.2 _ h).2,rfl⟩)
  refine ⟨P,m,?_⟩
  intro n w
  obtain ⟨a,y,q,r,e⟩ := l n w
  change V.atPair Q n a at q
  change V.atPair U n y at r
  rw [map_at b q,map_at u r]
  exact e

theorem movingPolicy.sequence (p : movingPolicy a' H θ C D X J)
    (s : movingPick a' X J I' L') (m : lengthRead V δ (V.app a'.H δ) d) :
    ∃ Q P U, variedSeries a' H θ C D X J d I' L' Q P U := by
  obtain ⟨Q,q,e⟩ := joinMaps a'.table.1 (lift_map a'.emb m.1)
  obtain ⟨κ,A,x,l,k,v,r⟩ := p.states.start p.family
  obtain ⟨f,t,s₁⟩ := s.child p
  have dom := productImage a'.emb p.domain
  obtain ⟨U,u,w,c⟩ := requested_walk dom t q ((a'.emb.mem _ _).mpr r)
  obtain ⟨P,b,y⟩ := orderedMap q u dom
  refine ⟨Q,P,U,p,s,m,q,?_,b,u,⟨κ,A,x,l,k,v,w⟩,y,?_⟩
  · intro β h
    obtain ⟨i,g',a⟩ := a'.heightAt p.family.bound m h
    exact ⟨i,g',(e _ g').trans a⟩
  intro n h
  rw [c _ h,← y _ h]
  exact s₁ _ (b.2 _ h).1


end IU13B2.Dyadic.InternalTree.Loom
