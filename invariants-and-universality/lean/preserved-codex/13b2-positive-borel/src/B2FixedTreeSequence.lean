import B2FixedTreeDescent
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

/-- A single internal sequence witnessing continuous ill-foundedness. -/
def fixedDrop (V : ZFCModel.{0}) (L I J U α : V.obj) : Prop :=
  V.Map α V.omega (V.sUnion U) ∧
  (∀ i, V.mem i V.omega → V.mem (V.app α i) (V.app L i) ∧ V.Ordinal (V.app α i)) ∧
  ∀ i k j, V.mem i V.omega → V.mem k V.omega → V.atPair I i k →
    StageArrow V J i k j → V.mem (V.app α k) (V.app j (V.app α i))

theorem fixedOver.sequence {J' : V.obj} (d : fixedOver V L I J L' J' U' F')
    (r : chartRoster V L I J f E π R W) (c : chartCopy V L I J U F P A T f π R)
    (l : chartEnum V (V.app f L) T E) (q : chartBase V (V.app L V.empty))
    (m : fixedMeasure V (V.app L' V.empty) D Z θ μ)
    (tree : ∀ x, V.mem x D ↔ ActualAttemptNode V V.omega V.empty
      (V.app f I) E (V.app f J) π (V.app L V.empty) x)
    : ∃ α, fixedDrop V L' I J' U' α ∧
      ∀ k b, V.mem k V.omega → StageArrow V J' V.empty k b →
        V.app α k = V.app (V.app b μ) (V.app W k) := by
  have a k kw := d.outer.arrow _ k V.laws.infinity.1.1 kw (c.placed.tree.root k kw)
  obtain ⟨B,t⟩ := V.relate V.omega (V.sUnion U')
    (push J' (push μ (push W (V.env V.empty))))
    (fun s => fixedRead V (s 2) (s 3) (s 4) (s 5) (s 0) (s 1))
    (by unfold fixedRead StageArrow; sets16410)
  change V.Rel V.omega (V.sUnion U') B (fixedRead V J' μ W V.empty) at t
  obtain ⟨α,g,f⟩ := select t (by
    intro k kw
    obtain ⟨b,v⟩ := a _ kw
    have u := d.atNode r c l q m tree kw v
    exact ⟨_,(V.laws.union_spec _ _).mpr ⟨_,(d.levels.2 _ kw).1,u.2.2.1⟩,
      (d.read r c l q m tree kw v _).mpr rfl⟩)
  have eq k b (kw : V.mem k V.omega) (v : StageArrow V J' V.empty k b) :=
    (d.read r c l q m tree kw v _).mp (f _ kw)
  refine ⟨α,⟨g,?_,?_⟩,eq⟩
  · intro k kw
    obtain ⟨b,v⟩ := a _ kw
    rw [eq _ _ kw v]
    exact (d.atNode r c l q m tree kw v).2.2
  intro k i j kw iw h u
  obtain ⟨b,v⟩ := a _ kw
  obtain ⟨b',v'⟩ := a _ iw
  rw [eq _ _ kw v,eq _ _ iw v']
  exact d.across r c l q m tree kw iw h v v' u

end IU13B2.Dyadic.InternalTree.Loom
