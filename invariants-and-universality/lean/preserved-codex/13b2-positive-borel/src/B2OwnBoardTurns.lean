import B2OwnBoardBuild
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


variable {D₀ D₁ S₁ S₂ : V.obj}
variable {M₁ M₂ J₁ J₂ T₁ T₂ k₁ k₂ x₁ y₁ z₁ z₂ X₁ X₂ o₀ o₁ o₂ : V.obj}


variable (h : letterBoard V δ P S₁ S₂ d Q T E)
include h

theorem letterBoard.here (l : V.mem (boardPoint V V.empty n x y M₁ J) P) :
    V.mem (boardPoint V V.empty n x y M₁ J) T := by
  refine (h.turns _).mpr ⟨l,?_⟩
  rintro ⟨_,e⟩
  have s : V.empty = V.succ V.empty := (ordered_inj (M:=V) e).1
  have r := at_top V V.empty
  rw [←s] at r
  exact V.laws.empty_spec _ r

theorem letterBoard.waits :
    ¬ V.mem (boardPoint V (V.succ V.empty) n x y M₁ J) T :=
  fun v => ((h.turns _).mp v).2 ⟨_,rfl⟩

theorem letterBoard.ready
    (l : V.mem (boardPoint V (V.succ (V.succ V.empty)) n x y M₁ J) P) :
    V.mem (boardPoint V (V.succ (V.succ V.empty)) n x y M₁ J) T := by
  refine (h.turns _).mpr ⟨l,?_⟩
  rintro ⟨_,e⟩
  have s : V.succ (V.succ V.empty) = V.succ V.empty := (ordered_inj (M:=V) e).1
  have t := at_top V (V.succ V.empty)
  rw [s] at t
  exact IU16410.not_self _ _ t

theorem letterBoard.read (l : V.atPair E a b) :
    boardAction V δ V.empty (V.succ V.empty) (V.succ (V.succ V.empty)) S₁ S₂ d Q a b := by
  obtain ⟨_,_,p,q,e⟩ := h.edges.1 _ l
  obtain ⟨rfl,rfl⟩ := ordered_inj e
  exact (h.edges.2 _ _ p q).mp l


end IU13B2.Dyadic.InternalTree.Loom
