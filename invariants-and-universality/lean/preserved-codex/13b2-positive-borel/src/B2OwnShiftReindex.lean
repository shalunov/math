import B2OwnShiftDomain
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


def wordOn (V : ZFCModel.{0}) (J Z F x X n z g : V.obj) :=
  ∀ Y H a t, V.sub X Y → blockPlacement V Y J H → wordRead V Z F H x a →
    risingTuple V n J t → shortRealizes V n z H t → V.app g t = a

theorem wordBook.reindex (r : wordBook V κ J W U N Z F A)
    (u : V.mem x U) (s : V.sub X κ) (w : V.mem n V.omega)
    (l : risingTuple V n X z) (a : V.Onto z n X)
    (b : risingTuple V (V.app N x) X (V.app Z x)) :
    ∃ g, V.mem g A ∧ wordOperation V κ W n g ∧ wordOn V J Z F x X n z g := by
  obtain ⟨p,m,c⟩ := risingTuple.selectRows r.ord s w l a b
  obtain ⟨e,v⟩ := r.entry _ u
  obtain ⟨g,d,k,h⟩ := r.index _ _ _ _ (r.widths.2 _ u).1 w m e v
  refine ⟨g,d,k,?_⟩
  intro Y H a' t y q o t' eq
  obtain ⟨b',v',j,f⟩ := q.pull (b.widen y)
  rw [←(r.towordSystem.decode u j v').mp o]
  apply h _ _ (t'.widen r.sub) (v'.widen r.sub)
  intro i l'
  rw [f _ l',eq _ (m.1.2 _ l').1,c _ l']

theorem wordBook.buildAt (r : wordBook V κ J W U N Z F A) (w : V.mem n V.omega)
    (l : risingTuple V n X z) (s : V.sub X κ) (v : V.mem f A)
    (m : wordOperation V κ W n f) (a : V.sub X Y)
    (k : risingTuple V n J t₀) (c : shortComposite V z H t₀) :
    ∃ x, wordSample V U Z F Y H x (V.app f t₀) := by
  obtain ⟨x,u,e,d,q⟩ := r.code _ _ _ w (l.widen s) v m
  refine ⟨x,u,(r.towordSystem.cover u).mpr ?_,?_⟩
  · rw [e,d]
    exact l.widen a
  have z' : shortComposite V (V.app Z x) H t₀ := d.symm ▸ c
  have y' : risingTuple V (V.app N x) J t₀ := e.symm ▸ k
  exact (r.towordSystem.decode u z' y').mpr (by rw [q])

end IU13B2.Dyadic.InternalTree.Loom
