import B2FixedTreeSyntax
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

theorem relativeTicket.onTransitive {C D : Pred V} (h : relativeTicket V C)
    (r : ∀ X, V.isTrans X → ∀ s, (∀ i, V.mem (s i) X) → (C X s ↔ D X s)) :
    relativeTicket V D := by
  obtain ⟨φ,t⟩ := h
  exact ⟨φ,fun X a s w => (t _ a _ w).trans (r X a s w)⟩

variable {C : V.obj → (Nat → V.obj) → V.obj → V.obj → Prop}
variable {D₁ : V.obj → (Nat → V.obj) → V.obj → Prop}

theorem relativeTicket.eachEdge (i : Nat)
    (h : relativeTicket V (fun X s => C X (fun n => s (n + 1 + 1)) (s 1) (s 0))) :
    relativeTicket V (fun X s => ∀ x y, V.atPair (s i) x y → C X s x y) := by
  have p : relativeTicket V (fun X s => ∀ x, V.mem x X → ∀ y, V.mem y X →
      V.atPair (s i) x y → C X s x y) := by
    apply relativeTicket.each
    apply relativeTicket.each
    exact (relativeTicket.atPair _ _ _ _).imp h
  apply p.onTransitive
  intro X a s u
  exact ⟨fun b x y m => by
    obtain ⟨v,w⟩ := sharp_ambient_ordered_mem_fields a (a _ (u i) _ m)
    exact b x v y w m,fun b x _ y _ => b x y⟩

theorem relativeTicket.unpair (i : Nat)
    (h : relativeTicket V (fun X s => C X (fun n => s (n + 1 + 1)) (s 1) (s 0))) :
    relativeTicket V (fun X s => ∃ x y, s i = V.ordered x y ∧ C X s x y) := by
  have p : relativeTicket V (fun X s => ∃ x, V.mem x X ∧ ∃ y, V.mem y X ∧
      s i = V.ordered x y ∧ C X s x y) := by
    apply relativeTicket.some
    apply relativeTicket.some
    exact (relativeTicket.pair _ _ _ _).both h
  apply p.onTransitive
  intro X a s u
  constructor
  · rintro ⟨x,_,y,_,t⟩
    exact ⟨x,y,t⟩
  rintro ⟨x,y,e,t⟩
  obtain ⟨v,w⟩ := sharp_ambient_ordered_mem_fields a (e ▸ u i)
  exact ⟨x,v,y,w,e,t⟩

theorem relativeTicket.output (i j : Nat)
    (h : relativeTicket V (fun X s => D₁ X (fun n => s (n+1)) (s 0))) :
    relativeTicket V (fun X s => ∃ y, V.atPair (s i) (s j) y ∧ D₁ X s y) := by
  have p : relativeTicket V (fun X s => ∃ y, V.mem y X ∧ V.atPair (s i) (s j) y ∧ D₁ X s y) := by
    apply relativeTicket.some
    exact (relativeTicket.atPair _ _ _ _).both h
  apply p.onTransitive
  intro X a s u
  exact ⟨by rintro ⟨y,_,q⟩; exact ⟨y,q⟩,by
    rintro ⟨y,q,t⟩
    exact ⟨y,Emb.edge_mem a (u i) q,q,t⟩⟩


end IU13B2.Dyadic.InternalTree.Loom
