import B2OwnAlgebraOrdinals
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


structure realizedWords (V : ZFCModel.{0}) (κ H γ A J U N Z F T π L : V.obj)
    (ops : List V.obj) : Prop extends wordStretch V κ J (V.app H κ) U N Z F A T π where
  constants : ∀ a, V.mem a (V.app H γ) → ∃ x, baseWord V U V.empty N Z F x a ∧ V.app π x = a
  letters : wordLetters V κ J U Z F L
  rows : containsRows V κ (V.app H κ) A
  action : ∀ R ∈ ops, actsOnWords V κ (V.app H κ) A R

/-- The family is chosen before the second test and the closure graph.
The carrier, all placements, and the increasing sequence of generators
are sets in the same model. -/
theorem omegaOneGood.realize (p : omegaOneGood V κ) (h : Inaccessible V κ)
    (v : levels V κ H) (u : V.mem γ κ) (t : V.Product (V.app H κ) (V.app H κ) P)
    (ops : List V.obj) (run : ∀ R ∈ ops, V.Map R P (V.app H κ)) :
    ∃ A, IU13B1.Large.Small V κ A ∧ ∀ β f E, V.mem β κ → V.AtMost A β → V.Map f κ κ →
      ∃ J U N Z F T π L, realizedWords V κ H γ A J U N Z F T π L ops ∧
        (∀ i, V.mem i J → V.mem β i ∧ V.mem V.omega i ∧ shiftClosed V i ∧ closesGraph V f i) ∧
        rankAgreement V H E J := by
  obtain ⟨R,m,y⟩ := readsFirst.make (v.trans h.1.1 (at_top _ _)) t
  obtain ⟨A,D,b⟩ := p.algebra h v u t (R :: ops) (by
    intro x a
    rcases List.mem_cons.mp a with rfl|a
    · exact m
    exact run x a)
  refine ⟨A,b.small,?_⟩
  intro β f E k s d
  obtain ⟨J,U,N,Z,F,T,π,r,z,w⟩ := p.stretch h v d k s b.index b.sep b.action E
  obtain ⟨L,l⟩ := r.indices b.rows (b.more _ (by simp)) y
  refine ⟨J,U,N,Z,F,T,π,L,⟨r,?_,l,b.rows,fun _ a => b.more _ (List.mem_cons_of_mem R a)⟩,z,w⟩
  intro a i
  obtain ⟨x,q⟩ := r.base b.constants i
  exact ⟨x,q,r.fixed b.constants (v.trans h.1.1 (below_top u)) i q⟩

end IU13B2.Dyadic.InternalTree.Loom
