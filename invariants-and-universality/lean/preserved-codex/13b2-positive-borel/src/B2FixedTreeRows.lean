import B2FixedTreeQuantifiers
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

local macro "fixed_tickets" : tactic => `(tactic| repeat first | apply relativeTicket.map | apply relativeTicket.sub | apply relativeTicket.both | apply relativeTicket.inside | apply relativeTicket.hit | apply relativeTicket.iff | apply relativeTicket.either | apply relativeTicket.eq | apply relativeTicket.mem | apply relativeTicket.atPair | apply relativeTicket.pair | apply relativeTicket.succ | apply relativeTicket.each | apply relativeTicket.some | apply relativeTicket.neg | apply relativeTicket.imp)

/-- The domain can be reconstructed in V. This formulation makes
    truth absolute even when the domain set is not a named parameter. -/
def fixedAttemptRow (V : ZFCModel.{0}) (n e σ Q : V.obj) :=
  (∀ t, V.mem t σ → ∃ x y, t = V.ordered x y ∧
    (∃ k, V.mem k n ∧ V.atPair e k x) ∧ V.mem y Q) ∧
  (∀ k x, V.atPair e k x → V.mem k n → ∃ y, V.mem y Q ∧ V.atPair σ x y) ∧
  ∀ x u, V.atPair σ x u → ∀ y v, V.atPair σ y v →
    (x = y ↔ u = v) ∧ (V.mem x y ↔ V.mem u v)

theorem fixedAttemptRow.ticket (V : ZFCModel.{0}) (n e r q : Nat) :
    relativeTicket V (fun _ s => fixedAttemptRow V (s n) (s e) (s r) (s q)) := by
  unfold fixedAttemptRow
  apply relativeTicket.both
  · apply relativeTicket.inside
    apply relativeTicket.unpair
    fixed_tickets
  apply relativeTicket.both
  · apply relativeTicket.eachEdge
    fixed_tickets
  apply relativeTicket.eachEdge
  apply relativeTicket.eachEdge
  fixed_tickets

theorem fixedAttemptRow.iff :
    fixedAttemptRow V n e σ Q ↔ ∃ D, AttemptPrefixDomain V e n D ∧ AttemptAtomic V σ D Q := by
  constructor
  · rintro ⟨s,t,l⟩
    obtain ⟨D,d⟩ := V.cut (V.sUnion (V.sUnion e)) (push n (V.env e))
      (fun s => ∃ k, V.mem k (s 1) ∧ V.atPair (s 2) k (s 0)) (by sets16410)
    have c : AttemptPrefixDomain V e n D := by
      intro x
      rw [d]
      refine ⟨fun h => h.2,?_⟩
      rintro ⟨k,m,r⟩
      exact ⟨(V.laws.union_spec _ _).mpr ⟨V.pair k x,(V.laws.union_spec _ _).mpr
        ⟨V.ordered k x,r,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,
        (V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,k,m,r⟩
    refine ⟨D,c,⟨?_,?_⟩,fun x y u v a b => l _ _ a _ _ b⟩
    · intro w a
      obtain ⟨x,y,r,p,q⟩ := s _ a
      exact ⟨x,y,(c _).mpr p,q,r⟩
    intro x a
    obtain ⟨k,m,r⟩ := (c _).mp a
    obtain ⟨y,w,o⟩ := t _ _ r m
    exact ⟨y,w,o,fun _ b => (l _ _ b _ _ o).1.mp rfl⟩
  rintro ⟨D,c,m,u⟩
  refine ⟨?_,?_,fun _ _ a _ _ b => u _ _ _ _ a b⟩
  · intro x a
    obtain ⟨i,y,b,l,t⟩ := m.1 _ a
    exact ⟨i,y,t,(c _).mp b,l⟩
  intro k x h b
  obtain ⟨y,z,t,_⟩ := m.2 _ ((c _).mpr ⟨k,b,h⟩)
  exact ⟨_,z,t⟩


end IU13B2.Dyadic.InternalTree.Loom
