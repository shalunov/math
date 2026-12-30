import B2FixedTreeChild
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

def fixedDomain (V : ZFCModel.{0}) (f D : V.obj) :=
  (∀ x, V.mem x D → ∃ y, V.atPair f x y) ∧ (∀ x y, V.atPair f x y → V.mem x D)

def fixedTest (V : ZFCModel.{0}) (b : Bool) (f g D : V.obj) :=
  (∀ t, V.mem t D → ∃ x y, t = V.ordered x y ∧
    ∃ u, V.atPair f x u ∧ ∃ v, V.atPair g y v ∧ testAt V b u v) ∧
  (∀ x u, V.atPair f x u → ∀ y v, V.atPair g y v → testAt V b u v → V.atPair D x y)

theorem fixedTest.iff {b : Bool} :
    fixedTest V b f j D ↔ ShortBinaryTest V f j D b := by
  constructor
  · rintro ⟨p,q⟩ z
    constructor
    · intro h
      obtain ⟨x,y,t,u,m,v,n,s⟩ := p _ h
      exact ⟨x,y,u,v,m,n,t,s⟩
    rintro ⟨x,y,u,v,m,n,rfl,s⟩
    exact q x u m y v n s
  intro t
  constructor
  · intro z h
    obtain ⟨x,y,u,v,m,n,s,w⟩ := (t z).mp h
    exact ⟨x,y,s,u,m,v,n,w⟩
  intro x u m y v n s
  exact (t _).mpr ⟨x,y,u,v,m,n,rfl,s⟩

def fixedFields (V : ZFCModel.{0}) (X : V.obj) (b : Bool) :=
  (∀ f, V.mem f X → ∃ D, V.mem D X ∧ fixedDomain V f D) ∧
  ∀ f, V.mem f X → ∀ g, V.mem g X → ∃ D, V.mem D X ∧ fixedTest V b f g D

theorem fixedTest.ticket (V : ZFCModel.{0}) (b : Bool) (x y : Nat) :
    relativeTicket V (fun _ s => testAt V b (s x) (s y)) := by
  cases b
  · exact relativeTicket.mem V x y
  exact relativeTicket.eq V x y

theorem fixedFields.move {b : Bool}
    (p : fixedFields V X b) (e : Elementary V X Y j)
    (a : V.isTrans X) (t : V.isTrans Y) (x : V.mem u X) : fixedFields V Y b := by
  have w : relativeTicket V (fun X _ => fixedFields V X b) := by
    unfold fixedFields fixedDomain fixedTest
    repeat' first | apply fixedTest.ticket | apply relativeTicket.both | apply relativeTicket.each |
      apply relativeTicket.some | apply relativeTicket.inside | apply relativeTicket.imp |
      apply relativeTicket.mem | apply relativeTicket.eachEdge | apply relativeTicket.unpair |
      apply relativeTicket.output | apply relativeTicket.atPair | apply relativeTicket.outExists
  exact (w.move (s:=fun _ => u) e a t 0 x (fun _ _ => x)).mp p

end IU13B2.Dyadic.InternalTree.Loom
