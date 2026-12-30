import B2CompactClause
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


variable {C EL ER ML MR Fl Fr Bdy o : V.obj}
def lightNotebook (V : ZFCModel.{0}) (D e o C EL ER ML MR Fl Fr Bdy U E S : V.obj) :=
  lightClosed V D e o U E ∧
    ∀ c, V.mem c C → ∀ p, V.mem p E →
      (lightTrue V D e o U S c p ↔ lightClause V D e o C EL ER ML MR Fl Fr Bdy U E S c p)

theorem lightNotebook.ticket (V : ZFCModel.{0}) (D e o C EL ER ML MR Fl Fr Bdy U E S : Nat) :
    relativeTicket V (fun _ s => lightNotebook V (s D) (s e) (s o) (s C) (s EL) (s ER)
      (s ML) (s MR) (s Fl) (s Fr) (s Bdy) (s U) (s E) (s S)) := by
  unfold lightNotebook lightClosed
  repeat' first | apply lightTrue.ticket | apply lightClause.ticket |
    apply relativeTicket.both | apply relativeTicket.inside |
    apply relativeTicket.iff

abbrev savedLight (G : SharpEMDecoder V) (D U E T : V.obj) :=
  lightNotebook V D V.empty V.omega G.C G.EL G.ER G.ML G.MR G.Fl G.Fr G.Bdy U E T

theorem lightReserve.truth (a : lightReserve V D V.empty V.omega A)
    (l : V.sub G.C (V.power A))
    (t : ∀ c f, V.mem c G.C → V.Map f V.omega (V.power A) →
      (V.atPair R c f ↔ sharpEMClause G (V.power A) V.empty R c f)) :
    ∃ E T, V.mem E (V.power (V.power (V.power A))) ∧ V.mem T (V.power (V.power (V.power A))) ∧
      lightEnv V D (V.power A) E ∧ savedLight G D (V.power A) E T ∧
      ∀ c, V.mem c G.C → ∀ f, V.Map f V.omega (V.power A) →
        ∀ p, lightRow V D V.empty V.omega (V.power A) p f →
        (lightTrue V D V.empty V.omega (V.power A) T c p ↔ V.atPair R c f) := by
  obtain ⟨E,v,u⟩ := a.env
  obtain ⟨T,w,b⟩ := a.store l R
  refine ⟨E,T,v,w,u,⟨u.closed,?_⟩,b⟩
  intro c z p y
  obtain ⟨f,m,k⟩ := u.1 _ y
  exact (b _ z _ m _ k).trans ((t _ _ z m).trans
    (k.clause m y u.closed (fun _ i _ _ _ _ j r => b _ i _ j _ r)).symm)

end IU13B2.Dyadic.InternalTree.Loom
