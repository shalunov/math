import B2OwnHeightClosure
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


def frontPiece (V : ZFCModel.{0}) (z i p : V.obj) :=
  ∀ t, V.mem t p ↔ V.mem t z ∧ ∃ k y, t = V.ordered k y ∧ V.mem y i

theorem frontPiece.cut (V : ZFCModel.{0}) (z i : V.obj) :
    ∃ p, frontPiece V z i p :=
  V.cut z (V.env i) (fun s => ∃ k y, s 0 = V.ordered k y ∧ V.mem y (s 1)) (by sets16410)

theorem frontPiece.edge (p : frontPiece V z i P) :
    V.atPair P x y ↔ V.atPair z x y ∧ V.mem y i := by
  change V.mem (V.ordered x y) P ↔ _
  rw [p]
  constructor
  · rintro ⟨s,k,l,d,e⟩
    exact ⟨s,(ordered_inj d).2.symm ▸ e⟩
  exact fun ⟨s,e⟩ => ⟨s,x,y,rfl,e⟩

theorem frontPiece.fields (p : frontPiece V z i P) (h : V.mem a P) :
    ∃ k y, a = V.ordered k y ∧ V.atPair z k y ∧ V.mem y i := by
  obtain ⟨d,k,y,rfl,l⟩ := (p _).mp h
  exact ⟨k,y,rfl,d,l⟩

theorem frontPiece.bounded (p : frontPiece V z i P) (m : V.Map z n J) (a : V.mem n V.omega)
    (c : shiftClosed V i) (o : V.Ordinal κ) (w : V.mem V.omega i)
    (u : V.mem i κ) (v : levels V κ H) : V.mem P (V.app H i) := by
  have j := v.ordinals o (below_top u)
  refine c.finite o w u v (finite_sub (fun _ z => ((p _).mp z).1) (finite_map a m)) ?_
  intro x g
  obtain ⟨k,y,rfl,e,r⟩ := p.fields g
  exact c.ordered o w u v (j _ (o.2.1 _ u _ w _ (V.omega_ord.1 _ a _ (pair_domain m e).1))) (j _ r)

end IU13B2.Dyadic.InternalTree.Loom
