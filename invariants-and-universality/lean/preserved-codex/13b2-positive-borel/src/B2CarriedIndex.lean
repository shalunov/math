import B2MarkedBankDemand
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


def readKit (G : SharpEMDecoder V) : Nat → V.obj
  | 0 => V.omega
  | 1 => V.empty
  | 2 => G.C
  | 3 => G.EL
  | 4 => G.ER
  | 5 => G.ML
  | 6 => G.MR
  | 7 => G.Fl
  | 8 => G.Fr
  | 9 => G.Bdy
  | n + 10 => sharpTag V n

def kitCells (V : ZFCModel.{0}) (t : Nat → V.obj) (ν J N z : V.obj) :=
  V.atPair z (t 10) (t 0) ∧
  V.atPair z (t 11) (t 1) ∧
  V.atPair z (t 12) (t 2) ∧
  V.atPair z (t 13) (t 3) ∧
  V.atPair z (t 14) (t 4) ∧
  V.atPair z (t 15) (t 5) ∧
  V.atPair z (t 16) (t 6) ∧
  V.atPair z (t 17) (t 7) ∧
  V.atPair z (t 18) (t 8) ∧
  V.atPair z (t 19) (t 9) ∧
  V.atPair z (t 20) ν ∧
  V.atPair z (t 21) J ∧
  V.atPair z (t 22) N

theorem kitCells.exact (G : SharpEMDecoder V) (ν J N z : V.obj) :
    kitCells V (readKit G) ν J N z ↔ rowParams G ν J N z := Iff.rfl

theorem readKit.low (G : SharpEMDecoder V) (r : rowLimit V κ W) :
    ∀ i, V.mem (readKit G i) (V.app W κ) := by
  have w := r.levelsOk.ordinals r.ord (at_top _ _) _ r.infinite
  have t := r.levelsOk.trans r.ord (at_top _ _) _ w
  have c := r.codes G
  obtain ⟨_,_,l₁,l₂,l₃,l₄,_,l₅,l₆,l₇⟩ := G.literal
  rintro (_|_|_|_|_|_|_|_|_|_|n)
  · exact w
  · exact t _ V.laws.infinity.1.1
  · exact c
  · exact r.rel c w l₁
  · exact r.rel c w l₂
  · exact r.rel c w l₃
  · exact r.rel c w l₄
  · exact r.rel c c l₅
  · exact r.rel c c l₆
  · exact r.rel c c l₇
  exact t _ (emCompiler_sharp_tag_natural V n)

theorem kitCells.ticket (V : ZFCModel.{0}) (e : Nat → Nat) (a b c d : Nat) :
    relativeTicket V (fun _ s => kitCells V (s ∘ e) (s a) (s b) (s c) (s d)) := by
  unfold kitCells Function.comp
  repeat' first | apply relativeTicket.both | apply relativeTicket.atPair

end IU13B2.Dyadic.InternalTree.Loom
