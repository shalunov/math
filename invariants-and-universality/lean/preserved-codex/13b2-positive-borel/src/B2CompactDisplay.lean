import B2CompactTruth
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
def lightDisplay (V : ZFCModel.{0}) (D e o C U E S X δ ν β W N : V.obj) :=
  ∀ c, V.mem c C → ∀ z, V.mem z W →
    ∃ p, V.mem p E ∧ ∃ a, V.mem a E ∧ ∃ b, V.mem b E ∧ ∃ y, V.mem y E ∧ ∃ f, V.mem f E ∧
      lightRow V D e o U p z ∧
      lightShift V D e o U p a ν ∧ lightShift V D e o U a b δ ∧
      lightShift V D e o U b y X ∧ lightShift V D e o U y f β ∧
      (V.atPair N c z ↔ lightTrue V D e o U S c f)

theorem lightRow.ticket (V : ZFCModel.{0}) (D e o U p f : Nat) :
    relativeTicket V (fun _ s => lightRow V (s D) (s e) (s o) (s U) (s p) (s f)) := by
  unfold lightRow
  repeat' first | apply relativeTicket.inside | apply relativeTicket.iff |
    apply lightCell.ticket | apply relativeTicket.atPair

theorem lightDisplay.ticket (V : ZFCModel.{0}) (D e o C U E S X δ ν β W N : Nat) :
    relativeTicket V (fun _ s => lightDisplay V (s D) (s e) (s o) (s C) (s U) (s E) (s S)
      (s X) (s δ) (s ν) (s β) (s W) (s N)) := by
  unfold lightDisplay
  repeat' first | apply lightRow.ticket | apply lightTrue.ticket | apply lightShift.ticket |
    apply relativeTicket.inside | apply relativeTicket.hit | apply relativeTicket.both |
    apply relativeTicket.iff | apply relativeTicket.atPair

theorem lightDisplay.fromReads
    (r : replyReads G H δ X ν β U R N) (s : V.sub (V.app H ν) U)
    (env : lightEnv V D U E)
    (w : ∀ z, V.mem z W ↔ V.Map z V.omega (V.app H ν))
    (a : ∀ c, V.mem c G.C → ∀ f, V.Map f V.omega U → ∀ p, lightRow V D V.empty V.omega U p f →
      (lightTrue V D V.empty V.omega U T c p ↔ V.atPair R c f)) :
    lightDisplay V D V.empty V.omega G.C U E T X δ ν β W N := by
  intro c cc z zw
  have m := (w _).mp zw
  have mu := fixedMapUp s m
  obtain ⟨b₁,b₂,b₃,b₄,m₁,m₂,m₃,u,v,d,m₄,q,t⟩ := r _ _ cc m
  obtain ⟨p,y,k⟩ := env.2 _ mu
  obtain ⟨p₁,y₁,k₁⟩ := env.2 _ m₁
  obtain ⟨p₂,y₂,k₂⟩ := env.2 _ m₂
  obtain ⟨p₃,y₃,k₃⟩ := env.2 _ m₃
  obtain ⟨p₄,y₄,k₄⟩ := env.2 _ m₄
  exact ⟨_,y,_,y₁,_,y₂,_,y₃,_,y₄,k,
    (k.prepend mu m₁ u).mpr k₁,(k₁.prepend m₁ m₂ v).mpr k₂,
    (k₂.prepend m₂ m₃ d).mpr k₃,(k₃.prepend m₃ m₄ q).mpr k₄,
    t.trans (a _ cc _ m₄ _ k₄).symm⟩

end IU13B2.Dyadic.InternalTree.Loom
