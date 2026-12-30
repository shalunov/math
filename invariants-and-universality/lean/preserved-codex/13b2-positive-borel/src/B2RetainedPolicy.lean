import B2RosterAdmission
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

/-- One legal nonempty offer. The first prefix is read from the
    current input. Its second prefix extends the string saved at the
    indicated earlier move. The ordinal words are existential, and
    do not form part of the visible history. -/
def retainedOffer (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (d c X ξ τ W A K L : V.obj) (x I J k m : a.ext.obj) :=
  ∃ p n u v f w r κ μ N Y β,
    V.mem p V.omega ∧ a.ext.mem (a.emb.j p) (a.ext.succ k) ∧
    V.mem n V.omega ∧ a.ext.mem (a.emb.j n) (a.ext.succ k) ∧
    V.Map f n ξ ∧ V.Map w (V.succ n) ξ ∧ V.sub f w ∧
    takeBits a.ext x (a.emb.j (V.succ n)) (a.emb.j u) ∧
    (∃ η₀ i b T, moveTag a.ext (a.ext.app a.F (a.ext.app I (a.emb.j p))) η₀ i (a.emb.j n) b T ∧
      takeBits a.ext (a.emb.j v) (a.emb.j n) b) ∧
    a.emb.j r = a.ext.app J (a.emb.j p) ∧ r = V.ordered μ Y ∧ V.mem μ κ ∧
    V.atPair L (V.ordered f r) β ∧
    m = a.emb.j (V.ordered κ (V.ordered (V.ordered p (V.ordered (V.succ n) v)) N)) ∧
    V.atPair K (V.ordered w (V.ordered κ (V.ordered (V.ordered p (V.ordered (V.succ n) v)) N))) β ∧
    freshRecord G a d c X τ W A w (V.succ n) u v β κ N

def rootOffer (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (d c X τ W A j K : V.obj) (m : a.ext.obj) :=
  ∃ κ N p, m = a.emb.j (V.ordered κ (V.ordered (V.ordered p (V.ordered V.empty V.empty)) N)) ∧
    V.atPair K (V.ordered V.empty (V.ordered κ (V.ordered (V.ordered p (V.ordered V.empty V.empty)) N))) j ∧
    freshRecord G a d c X τ W A V.empty V.empty V.empty V.empty j κ N

/-- A rule on single letters at actual positions. No priority or
    extension property for future offers is included in the rule. -/
structure tagPolicy (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (d c X ξ τ W A j K L : V.obj) (x R P I J : a.ext.obj) : Prop where
  start : rootOffer G a d c X τ W A j K (a.ext.app a.F (a.ext.app I a.ext.empty))
  later : ∀ k m, a.ext.mem k a.ext.omega → a.ext.mem m (a.emb.j (V.app a.H δ)) →
    (a.ext.atPair R (a.ext.app P (a.ext.succ k)) m ↔
      a.ext.mem (a.ext.app (a.emb.j d) (a.ext.app a.F (a.ext.app I k)))
        (a.ext.app (a.emb.j d) m) ∧
      (rootOffer G a d c X τ W A j K m ∨ retainedOffer G a d c X ξ τ W A K L x I J k m))


end IU13B2.Dyadic.InternalTree.Loom
