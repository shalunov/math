import B2OwnShiftRankPair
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


def twoTests (V : ZFCModel.{0}) (D E i j x y : V.obj) :=
  (∃ u, x = V.ordered i u ∧ V.atPair D u y) ∨
    (∃ u, x = V.ordered j u ∧ V.atPair E u y)

theorem twoTests.build (V : ZFCModel.{0}) (D E W P : V.obj) :
    ∃ T, V.Rel W P T (twoTests V D E V.empty (V.succ V.empty)) :=
  V.relate W P (push D (push E (push V.empty (V.env (V.succ V.empty)))))
    (fun s => twoTests V (s 2) (s 3) (s 4) (s 5) (s 0) (s 1)) (by unfold twoTests; sets16410)

theorem twoTests.first (d : i ≠ j) :
    twoTests V D E i j (V.ordered i x) y ↔ V.atPair D x y := by
  constructor
  · rintro (⟨u,e,v⟩|⟨u,e,v⟩)
    · exact (ordered_inj e).2.symm ▸ v
    exact (d (ordered_inj e).1).elim
  exact fun v => .inl ⟨x,rfl,v⟩

theorem twoTests.second (d : i ≠ j) :
    twoTests V D E i j (V.ordered j x) y ↔ V.atPair E x y := by
  constructor
  · rintro (⟨u,e,v⟩|⟨u,e,v⟩)
    · exact (d (ordered_inj e).1.symm).elim
    exact (ordered_inj e).2.symm ▸ v
  exact fun v => .inr ⟨x,rfl,v⟩

end IU13B2.Dyadic.InternalTree.Loom
