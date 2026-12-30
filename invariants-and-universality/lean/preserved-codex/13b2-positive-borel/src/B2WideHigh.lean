import B2WideArrows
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



variable (s₃ : stageCollapse V L I J U F α β P A T f π R)

include s₃ in
theorem stageCollapse.rootHeight :
    V.mem β (V.app L V.empty) ∧ V.mem β (V.app α V.empty) := by
  have w := V.laws.infinity.1.1
  have r := s₃.copy.placed.tree
  have bx := (s₃.copy.rootMap.1.2 _ s₃.domain).1
  rw [s₃.start] at bx
  obtain ⟨g,q⟩ := r.diagram.arrow _ _ w w (.inl rfl)
  have hi := (s₃.original.2 _ w).2 _ q
  rw [fixedReflexive r.diagram w q _ bx] at hi
  exact ⟨bx, hi⟩

include s₃ in
theorem stageCollapse.above (ob : V.Ordinal β) (nw : V.mem n V.omega) :
    V.sub β (V.app α n) := by
  have r := s₃.copy.placed.tree
  have w := V.laws.infinity.1.1
  obtain ⟨j,v⟩ := r.diagram.arrow _ _ w nw (r.root _ nw)
  have e := r.diagram.admissible _ _ _ w nw (r.root _ nw) v
  have a := e.ordinal_sub_image (r.diagram.ranks _ w) (r.diagram.ranks _ nw)
    s₃.rootHeight.1 ob
  exact fun _ m => (s₃.original.1.2.1 _ nw).2.1 _ ((s₃.original.2 _ nw).2 _ v) _ (a _ m)

include s₃ in
theorem stageCollapse.regularRoot (h : Inaccessible V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (a : stageSegments V L U α D) :
    V.Cofinality (V.app α V.empty) (V.app α V.empty) ∧
      ∃ H', levels V (V.app α V.empty) H' ∧ V.app D V.empty = V.app H' (V.app α V.empty) := by
  have w := V.laws.infinity.1.1
  have o := s₃.original.1.2.1 _ w
  have z := (s₃.original.2 _ w).1
  have t := (a.2 _ w).2.1
  rw [x] at o z t
  have b := stageLevel.root h v o.2 o.1
  obtain ⟨H',v'⟩ := v.restrict h.1.1 b
  exact ⟨stageRegular.rank h v o.1 o.2 z,_,v',
    (stageLevel.identify h v b t).trans (v.agree v' h.1.1 (below_top b) (at_top _ _))⟩

end IU13B2.Dyadic.InternalTree.Loom
