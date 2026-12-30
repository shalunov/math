import B2OwnReplyAnswer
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



theorem returnLaw.moved (law : returnLaw V B (readKit G) δ Q c)
    (s : chartLists V B) (d : V.mem δ X) (o : V.Ordinal δ)
    (rx : V.mem A X) (lev : stageLevel V X η A)
    (mr : V.mem m A) (a : m = V.ordered μ (V.ordered y N))
    (ed : V.mem η δ) (md : V.mem μ δ)
    (tr : V.isTrans X) (arrow : Elementary V X B f) (keep : V.app f δ = δ)
    (ck : V.mem χ (V.app f μ))
    (cell : lowerRequest V B (readKit G) ν Y χ z) (hit : V.atPair (V.app f N) c z) :
    V.atPair Q (V.app f m) (V.ordered ν Y) := by
  have em := tr _ d _ ed
  have inside {x} (p : V.mem x δ) : V.mem (V.app f x) δ := by
    have q := (arrow.mem_iff (tr _ d _ p) d).mpr p
    rwa [keep] at q
  have r := tr _ rx _ mr
  have v := (stageLevel.image arrow tr s.trans em rx).mp lev
  refine law.answer (y:=V.app f y) s (keep ▸ (arrow.1.2 _ d).1) o (inside ed) (arrow.1.2 _ rx).1 v
    ((arrow.mem_iff r rx).mpr mr) ?_ (inside md) ck cell hit
  subst m
  have b := (sharp_ambient_ordered_mem_fields tr r).2
  rw [arrow.ordered tr s.trans r,arrow.ordered tr s.trans b]


end IU13B2.Dyadic.InternalTree.Loom
