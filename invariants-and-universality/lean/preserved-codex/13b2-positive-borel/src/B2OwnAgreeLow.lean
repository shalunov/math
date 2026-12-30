import B2OwnAgreeSelect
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


open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}


variable {S₀ : returnData V} {U' g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (q₀ : ownedQuotient V Z X j δ H A η k w T L p S₀)


include q₀ in
theorem ownedQuotient.literal (e : ownedIndex V A S₀ a D)
    (m : V.Map g₀ D A) (s' : V.mem g₀ A) :
    ∃ x, V.atPair (V.app S₀.f g₀) a x := by
  have r : relativeTicket V (fun _ s => ∀ x, V.mem x (s 0) →
      ∃ y, V.atPair (s 1) x y) := by
    apply relativeTicket.inside
    apply relativeTicket.outExists
  exact (q₀.inner.read r (push D (V.env g₀)) (by rintro (_|_); exact e.dom; exact s')).mp
    (fun _ v => ⟨_,(m.2 _ v).2⟩) _ e.hit

include q₀ in
theorem ownedQuotient.names (m : V.mem y S₀.B) :
    ∃ g a, V.atPair S₀.L g a ∧ V.atPair (V.app S₀.f g) a y := by
  have z := q₀.bridge.core
  rcases z.span _ m with ⟨x,h,rfl⟩|⟨g,a,s',i,_,e,u⟩
  · obtain ⟨g,gx,n,t⟩ := q₀.constant z.domain (q₀.sub _ h)
    have v : V.Map g S₀.K A := ⟨n.1,fun _ y => ⟨by rwa [t _ y],(n.2 _ y).2⟩⟩
    have low := q₀.lowRow z.domain (fun _ e => e) gx v
    have r : relativeTicket V (fun _ s => ∀ i, V.mem i (s 0) → V.atPair (s 1) i (s 2)) := by
      apply relativeTicket.inside
      apply relativeTicket.atPair
    refine ⟨_,_,q₀.lowRep q₀.emptyIndex low v,?_⟩
    exact (q₀.inner.read r (push S₀.K (push g (V.env x))) (by
      rintro (_|_|_); exact z.domain; exact low; exact h)).mp
        (fun i u => (t i u) ▸ (v.2 i u).2) _ q₀.emptyIndex.hit
  obtain ⟨D,g',k,low,n,sub⟩ := q₀.selection i s' ⟨_,e⟩
  obtain ⟨x,e'⟩ := q₀.literal k n low
  exact ⟨_,_,q₀.lowRep k low n,u _ (sub _ e') ▸ e'⟩

include q₀ in
theorem ownedQuotient.testInput (e : V.atPair S₀.L g₀ a) :
    V.mem g₀ A ∧ ∃ D, ownedIndex V A S₀ a D ∧ V.Map g₀ D A := by
  obtain ⟨h,b,D,Y,w,o,r,s',v,u,n⟩ := q₀.bridge.short.classes.entry e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) w
  obtain ⟨_,d,t⟩ := q₀.bridge.unary.read _ _ s'
  rw [← map_at q₀.bridge.core.graph d] at t
  exact ⟨o,_,⟨⟨r,u,(t _ r).mp v⟩,q₀.bridge.unary.small _ (q₀.bridge.unary.inDomain s').1 u⟩,n⟩


end IU13B2.Dyadic.InternalTree.Loom
