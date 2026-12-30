import B2SectionHistoryLag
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


def readTerminal (V : ZFCModel.{0}) (w B Q D R W Y : V.obj) :=
  ∃ m n G v e, V.mem m w ∧ n = V.succ m ∧ readChain V w B Q D R W n G ∧
    readUnique V G ∧ readRow V G m Y v e

theorem readTerminal.definable (V : ZFCModel.{0}) (w b q d r h y : Nat) :
    V.D (fun s => readTerminal V (s w) (s b) (s q) (s d) (s r) (s h) (s y)) := by
  unfold readTerminal
  repeat' first | apply readChain.definable | apply readRow.definable | apply readUnique.definable |
    apply ZFCModel.D.some | apply ZFCModel.D.both | apply ZFCModel.D.atom | apply ZFCModel.D.succEq

theorem readTerminal.start (h : readAt V V.omega B Q D R V.empty X u c) (W : V.obj) :
    readTerminal V V.omega B Q D R W X := by
  obtain ⟨r,t⟩ := readChain.empty V B Q D R W
  have b := V.laws.infinity.1.1
  exact ⟨_,_,_,_,_,b,rfl,r.append b h (fun _ _ _ _ m => (V.laws.empty_spec _ m).elim),
    r.uniqueAppend t,readAppend.iff.mpr (.inr ⟨rfl,rfl,rfl,rfl⟩)⟩

theorem readTerminal.minimal (t : V.isTrans X) (h : readTerminal V V.omega B Q D R W X) :
    ∃ Y, readTerminal V V.omega B Q D R W Y ∧
      ∀ Z, V.mem Z Y → ¬readTerminal V V.omega B Q D R W Z := by
  obtain ⟨C,r⟩ := V.cut (V.succ X) (push V.omega (push B (push Q (push D (push R (V.env W))))))
    (fun s => readTerminal V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 0)) (by apply readTerminal.definable)
  change ∀ y, V.mem y C ↔ V.mem y (V.succ X) ∧ readTerminal V V.omega B Q D R W y at r
  obtain ⟨Y,m,b⟩ := V.laws.foundation _ (nonempty_set ((r X).mpr ⟨at_top _ _,h⟩))
  obtain ⟨u,a⟩ := (r _).mp m
  refine ⟨_,a,fun Z w d => b _ w ((r _).mpr ⟨below_top ?_,d⟩)⟩
  rcases (V.mem_succ _ _).mp u with v|rfl
  · exact t _ v _ w
  exact w

end IU13B2.Dyadic.InternalTree.Loom
