import B2OwnAgreeCollapse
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


theorem ownedQuotient.outputIn (t : V.isTrans A) (u : V.mem g₀ A)
    (h : V.atPair g₀ a y) : V.mem y A := by
  have b := t _ u _ h
  have c := t _ b (V.pair a y) ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  exact t _ c _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))

include q₀ in
theorem ownedQuotient.selection (a₁ : V.mem a S₀.I) (u : V.mem g₀ A)
    (t : ∃ y, V.atPair (V.app S₀.f g₀) a y) :
    ∃ D g, ownedIndex V A S₀ a D ∧ V.mem g A ∧ V.Map g D A ∧
      V.sub (V.app S₀.f g) (V.app S₀.f g₀) := by
  have z := q₀.bridge.core
  have req : subsetFormula V (fun _ f _ x => ∃ y, V.atPair f x y) :=
    ⟨by int16410,fun _ _ _ => relativeTicket.outExists _ _ _⟩
  obtain ⟨D,hx,k,s'⟩ := q₀.path.split req _ q₀.low _ q₀.domain q₀.level _ z.domain _
    (q₀.sub _ u) _ q₀.domain
  have r : relativeTicket V (fun _ s => ∀ x, V.mem x (s 0) →
      (∃ y, V.atPair (s 1) x y) → V.mem x (s 2)) := by
    apply relativeTicket.inside
    exact relativeTicket.imp (relativeTicket.outExists _ _ _) (relativeTicket.mem _ _ _)
  have dx := q₀.bridge.unary.small _ hx k
  have hit := (q₀.inner.read r (push S₀.K (push g₀ (V.env D))) (by
    rintro (_|_|_); exact z.domain; exact u; exact dx)).mp
      (fun _ v h => (s' _ v).mpr h) _ (z.cover _ a₁) t
  have rq : requestFormula V (fun _ f _ _ _ x z => V.atPair f x z) :=
    ⟨by int16410,fun _ _ _ _ _ _ => relativeTicket.atPair _ _ _ _⟩
  obtain ⟨g,gx,m,n⟩ := q₀.path.obtainRow q₀.lists q₀.low q₀.domain q₀.level dx rq
    (q₀.sub _ u) hx hx hx (by
      intro x h
      obtain ⟨y,e⟩ := (s' _ (k _ h)).mp h
      exact ⟨_,q₀.sub _ (ownedQuotient.outputIn z.source u e),e⟩)
  have gm : V.Map g D A :=
    ⟨m.1,fun _ b => ⟨ownedQuotient.outputIn z.source u (n _ b),(m.2 _ b).2⟩⟩
  have y := q₀.lowRow dx k gx gm
  refine ⟨_,_,⟨⟨a₁,k,hit⟩,dx⟩,y,gm,(q₀.inner.read (relativeTicket.sub V 0 1) (push g (V.env g₀))
    (by rintro (_|_); exact y; exact u)).mp ?_⟩
  intro x h
  obtain ⟨i,j₀,rfl⟩ := m.1 _ h
  exact n _ j₀


end IU13B2.Dyadic.InternalTree.Loom
