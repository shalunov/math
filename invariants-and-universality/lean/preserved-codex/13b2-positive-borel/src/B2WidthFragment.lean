import B2FirstResponseLimit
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

/-- The code stores only the true cells of the width-restricted diagram.
    Both roles use the same parameters, the same parser and the same word. -/
def widthFragment (V : ZFCModel.{0}) (o e δ W C B X f κ N T : V.obj) :=
  ∃ Y E, Y = V.ordered X f ∧ V.atPair W κ E ∧
    ∀ c z, V.atPair N c z ↔ V.mem c C ∧ V.Map z o E ∧ typeTrial V o e B T δ Y κ c z

theorem widthFragment.read (l : levels V δ W) (k : V.mem κ δ) :
    widthFragment V V.omega V.empty δ W G.C B X f κ N T ↔
      namedClipping G W δ (V.ordered X f) B T κ N := by
  obtain ⟨_,m⟩ := l.1
  constructor
  · rintro ⟨_,_,rfl,a,h⟩
    obtain rfl := map_at m a
    exact h
  exact fun h => ⟨_,_,rfl,(m.2 _ (below_top k)).2,h⟩

def rankFragment (V : ZFCModel.{0}) (o e δ W C B A X f κ N α η : V.obj) :=
  V.mem κ δ ∧ ∃ T, rankTape V o e C A α η T ∧ widthFragment V o e δ W C B X f κ N T

theorem rankFragment.code (V : ZFCModel.{0}) (o e δ W C B A X f κ N α η : Nat) :
    V.D (fun s => rankFragment V (s o) (s e) (s δ) (s W) (s C) (s B) (s A) (s X)
      (s f) (s κ) (s N) (s α) (s η)) := by
  unfold rankFragment
  apply D.both
  · sets16410
  apply D.some
  apply D.both (rankTape.definable V (o+1) (e+1) (C+1) (A+1) (α+1) (η+1) 0)
  unfold widthFragment typeTrial
  sets16410

theorem playRow.fragment (r : playRow V G.C A B α η U D T)
    (v : levels V δ W) (k : V.mem κ δ)
    (c : namedClipping G W δ (V.ordered X f) B T κ N) :
    rankFragment V V.omega V.empty δ W G.C B A X f κ N α η := by
  obtain ⟨H,l,rfl⟩ := r.localRank
  obtain ⟨E,a⟩ := r.truth
  obtain ⟨_,m⟩ := l.1
  exact ⟨k,T,⟨H,_,E,D,(levels_code r.height).mpr l,(m.2 _ (at_top _ _)).2,a,fun c k z y => r.reads _ _ k y⟩,
    (widthFragment.read v k).mpr c⟩


end IU13B2.Dyadic.InternalTree.Loom
