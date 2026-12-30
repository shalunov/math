import B2RelativeTests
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

variable {C EL ER ML MR Fl Fr Bdy o : V.obj}

local macro "row_tickets" : tactic => `(tactic| repeat first | apply relativeTicket.both | apply relativeTicket.inside | apply relativeTicket.hit | apply relativeTicket.iff | apply relativeTicket.either | apply relativeTicket.eq | apply relativeTicket.mem | apply relativeTicket.atPair | apply relativeTicket.map | apply relativeTicket.sub | apply relativeTicket.pair | apply relativeTicket.succ | apply relativeTicket.each | apply relativeTicket.some | apply relativeTicket.neg | apply relativeTicket.imp)

def rowPush (V : ZFCModel.{0}) (o e U g f x : V.obj) :=
  V.atPair f e x ∧ ∀ i, V.mem i o → ∀ j, V.mem j o → j = V.succ i →
    ∀ y, V.mem y U → V.atPair g i y → V.atPair f j y

theorem rowPush.read (m : V.Map f V.omega U) :
    rowPush V V.omega V.empty U f r x ↔ sharpAssignmentPush V f r x :=
  ⟨fun p => ⟨p.1,by
    rintro n _ y a rfl b
    exact p.2 _ a _ (V.laws.infinity.1.2 _ a) rfl _ (pair_domain m b).2 b⟩,
   fun q => ⟨q.1,fun _ a _ _ b _ _ => q.2 _ _ _ a b⟩⟩

theorem rowPush.ticket (V : ZFCModel.{0}) (o e U g f x : Nat) :
    relativeTicket V (fun _ s => rowPush V (s o) (s e) (s U) (s g) (s f) (s x)) := by
  unfold rowPush
  row_tickets

def rowAtom (V : ZFCModel.{0}) (o U EL ER ML MR c f : V.obj) :=
  (∃ i, V.mem i o ∧ ∃ j, V.mem j o ∧ ∃ x, V.mem x U ∧
    V.atPair EL c i ∧ V.atPair ER c j ∧ V.atPair f i x ∧ V.atPair f j x) ∨
  ∃ i, V.mem i o ∧ ∃ j, V.mem j o ∧ ∃ x, V.mem x U ∧ ∃ y, V.mem y U ∧
    V.atPair ML c i ∧ V.atPair MR c j ∧ V.atPair f i x ∧ V.atPair f j y ∧ V.mem x y

theorem rowAtom.read (m : V.Map f V.omega U) :
    rowAtom V V.omega U G.EL G.ER G.ML G.MR c f ↔
      sharpAtomic V G.EL G.ER G.ML G.MR G.Mk V.empty c f := by
  constructor
  · rintro (⟨i,_,j,_,x,_,p⟩|⟨i,_,j,_,x,_,y,_,p⟩)
    · exact .inl ⟨i,j,x,p⟩
    exact .inr (.inl ⟨i,j,x,y,p⟩)
  rintro (⟨i,j,x,l,r,a,b⟩|⟨i,j,x,y,l,r,a,b,u⟩|⟨_,_,_,_,u⟩)
  · exact .inl ⟨i,(pair_domain m a).1,j,(pair_domain m b).1,x,(pair_domain m a).2,l,r,a,b⟩
  · exact .inr ⟨i,(pair_domain m a).1,j,(pair_domain m b).1,x,(pair_domain m a).2,
      y,(pair_domain m b).2,l,r,a,b,u⟩
  exact (V.laws.empty_spec _ u).elim

theorem rowAtom.ticket (V : ZFCModel.{0}) (o U EL ER ML MR c f : Nat) :
    relativeTicket V (fun _ s => rowAtom V (s o) (s U) (s EL) (s ER) (s ML) (s MR) (s c) (s f)) := by
  unfold rowAtom
  row_tickets


end IU13B2.Dyadic.InternalTree.Loom
