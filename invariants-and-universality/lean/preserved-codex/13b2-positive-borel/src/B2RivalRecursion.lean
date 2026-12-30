import B2RivalGrammar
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

local macro "row_tickets" : tactic => `(tactic| repeat first | apply relativeTicket.map | apply relativeTicket.sub | apply relativeTicket.both | apply relativeTicket.inside | apply relativeTicket.hit | apply relativeTicket.iff | apply relativeTicket.either | apply relativeTicket.eq | apply relativeTicket.mem | apply relativeTicket.atPair | apply relativeTicket.pair | apply relativeTicket.succ | apply relativeTicket.each | apply relativeTicket.some | apply relativeTicket.neg | apply relativeTicket.imp)


def rowClause (V : ZFCModel.{0}) (o e C EL ER ML MR Fl Fr Bdy U E S c f : V.obj) :=
  rowAtom V o U EL ER ML MR c f ∨
  (∃ d, V.mem d C ∧ ∃ r, V.mem r C ∧ V.atPair Fl c d ∧ V.atPair Fr c r ∧
    (V.atPair S d f → V.atPair S r f)) ∨
  (∃ d, V.mem d C ∧ V.atPair Bdy c d) ∧
    ∀ d, V.mem d C → V.atPair Bdy c d → ∀ x, V.mem x U →
      ∃ b, V.mem b E ∧ rowPush V o e U f b x ∧ V.atPair S d b

theorem rowClause.ticket (V : ZFCModel.{0}) (o e C EL ER ML MR Fl Fr Bdy U E S c f : Nat) :
    relativeTicket V (fun _ s => rowClause V (s o) (s e) (s C) (s EL) (s ER)
      (s ML) (s MR) (s Fl) (s Fr) (s Bdy) (s U) (s E) (s S) (s c) (s f)) := by
  unfold rowClause rowAtom rowPush
  row_tickets

def rowNotebook (V : ZFCModel.{0}) (o e C EL ER ML MR Fl Fr Bdy U E S : V.obj) :=
  (∀ f, V.mem f E → V.Map f o U ∧ ∀ x, V.mem x U → ∃ b, V.mem b E ∧ rowPush V o e U f b x) ∧
  ∀ c, V.mem c C → ∀ f, V.mem f E →
    (V.atPair S c f ↔ rowClause V o e C EL ER ML MR Fl Fr Bdy U E S c f)

theorem rowNotebook.ticket (V : ZFCModel.{0}) (o e C EL ER ML MR Fl Fr Bdy U E S : Nat) :
    relativeTicket V (fun _ s => rowNotebook V (s o) (s e) (s C) (s EL) (s ER)
      (s ML) (s MR) (s Fl) (s Fr) (s Bdy) (s U) (s E) (s S)) := by
  unfold rowNotebook
  apply relativeTicket.both
  · unfold rowPush
    row_tickets
  apply relativeTicket.inside
  apply relativeTicket.inside
  apply relativeTicket.iff
  · apply relativeTicket.atPair
  exact rowClause.ticket V (o+2) (e+2) (C+2) (EL+2) (ER+2) (ML+2) (MR+2)
    (Fl+2) (Fr+2) (Bdy+2) (U+2) (E+2) (S+2) 1 0

abbrev savedRows (G : SharpEMDecoder V) (U E S : V.obj) :=
  rowNotebook V V.omega V.empty G.C G.EL G.ER G.ML G.MR G.Fl G.Fr G.Bdy U E S

theorem rowClause.read (h : V.Map f V.omega U)
    (env : ∀ b, V.mem b E → V.Map b V.omega U)
    (p : ∀ x, V.mem x U → ∃ b, V.mem b E ∧ rowPush V V.omega V.empty U f b x) :
    rowClause V V.omega V.empty G.C G.EL G.ER G.ML G.MR G.Fl G.Fr G.Bdy U E R c f ↔
      sharpEMClause G U V.empty R c f := by
  unfold rowClause sharpEMClause
  rw [rowAtom.read h]
  refine or_congr Iff.rfl (or_congr ?_ (and_congr_right fun _ => ?_))
  · exact ⟨by rintro ⟨d,h₁,r,h₂,t⟩; exact ⟨d,r,h₁,h₂,t⟩,by rintro ⟨d,r,h₁,h₂,t⟩; exact ⟨d,h₁,r,h₂,t⟩⟩
  constructor
  · intro w d x dc br m
    obtain ⟨b,k,r,z⟩ := w _ dc br _ m
    exact ⟨b,env _ k,(rowPush.read h).mp r,z⟩
  intro w d dc br x m
  obtain ⟨b,k,r,z⟩ := w _ _ dc br m
  obtain ⟨b',g,a⟩ := p _ m
  have eq := sharp_assignment_push_unique h k (env _ g) r ((rowPush.read h).mp a)
  exact ⟨b',g,a,eq ▸ z⟩


end IU13B2.Dyadic.InternalTree.Loom
