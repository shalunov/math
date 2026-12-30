import B2OwnWordMark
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


def monochromeLists (V : ZFCModel.{0}) (D γ J : V.obj) :=
  ∀ n, V.mem n V.omega → ∀ z Z, risingTuple V n J z → risingTuple V n J Z →
    ∀ x, V.mem x γ → (V.atPair D x z ↔ V.atPair D x Z)

/-- Simultaneously homogenize a bounded ordinal family of arbitrary
tests of the whole increasing graph, for all internal finite lengths. -/
theorem omegaOneGood.partition (p : omegaOneGood V κ) (h : Inaccessible V κ)
    (r : V.mem γ κ) (D : V.obj) :
    ∃ J f, V.sub J κ ∧ orderedBlock V V.omegaOne J f ∧
      (∀ i, V.mem i J → V.mem γ i ∧ shiftClosed V i) ∧ monochromeLists V D γ J := by
  obtain ⟨B,c⟩ := addressBit.build V κ γ D
  obtain ⟨X,K,f,q,m⟩ := p B (fun _ z => ((c _).mp z).1)
  obtain ⟨J,g,s,u,b⟩ := m.positive
  have a := q.thin s
  obtain ⟨F,l,t⟩ := q.level
  have tower : markTower V κ B F X := ⟨h.2.2.1,h.2.1,l,t⟩
  have min (i) (j : V.mem i J) : V.mem γ i :=
    (a.cuts i j).minimal (ord_mem h.1.1 (a.ordinals _ j)) (ord_mem h.1.1 r) (u _ j)
      (tower.ordIn r) ((c _).mpr ⟨r,.inl rfl⟩) (by
        intro y v
        rcases ((c _).mp v).2 with e|⟨_,_,_,_,_,nw,ne,d,w,k,_⟩
        · exact .inl e
        exact .inr (d.above nw ne w k))
  refine ⟨J,g,a.ordinals,b,fun i v => ⟨min _ v,tower.closed (a.ordinals _ v) (a.cuts _ v)⟩,?_⟩
  intro n nw z Z v w x d
  by_cases e : n = V.empty
  · subst n
    rw [V.map_ext v.1 w.1 (fun _ t => (V.laws.empty_spec _ t).elim)]
  have o := V.laws.omegaOne_spec
  have low := o.1.1.1 _ o.2.1 _ V.laws.infinity.1.1
  have i := (b.1.2 _ low).1
  have later (y) (v : V.mem y J) : ¬V.mem y (V.app g V.empty) := by
    obtain ⟨k,t,rfl⟩ := b.2.1 _ v
    rcases o.1.1.2.2 _ _ low t with l|l|l
    · rw [l]
      exact fun h => not_self h
    · exact fun p' => not_self (h.1.1.2.1 _ (a.ordinals _ i) _ p' _ (b.2.2 _ _ low t l))
    exact (V.laws.empty_spec _ l).elim
  exact tower.homogeneous a c i (min _ i) d nw e
    ⟨v.1,fun _ h => later _ (v.1.2 _ h).1,v.2⟩ ⟨w.1,fun _ h => later _ (w.1.2 _ h).1,w.2⟩

end IU13B2.Dyadic.InternalTree.Loom
