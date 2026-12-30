import B2RosterCopyCount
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


theorem chartSmall.rigid (s₁ : chartSmall V X) (e : Elementary V X Y j)
    (a : V.isTrans X) (b : V.isTrans Y) (wx : V.mem V.omega X)
    (td : V.isTrans D) (d : Count V D) (ne : ∃ x, V.mem x D) :
    V.mem D Y ∧ V.app j D = D := by
  have s' := s₁.contains td d
  obtain ⟨p,m,u⟩ := V.onto_of_small d ne
  have q := s₁.map (V.refl_bound _) (a _ wx) m s'.1
  have z := (chartCountableFixed e a b wx s'.2 q m u td).1
  exact ⟨z ▸ (e.1.2 _ s'.2).1,z⟩

theorem stageChart.pullSection (m : Elementary V T T' j) (a : V.isTrans T) (b : V.isTrans T')
    (w : V.mem V.omega T) (q : V.mem Q T) (d : V.mem D T)
    (p₀ : V.mem p T) (e : Elementary V Q D p) (tq : V.isTrans Q) (td : V.isTrans D)
    (h : Count V (V.app j Q)) (l : chartSmall V (V.app j D))
    (o : V.mem V.omega (V.app j D)) : stageChart V Q D p := by
  have r := elementary_literal_map_image m a b q d p₀ e.1
  have tx := m.transitive a b q tq
  have ty := m.transitive a b d td
  have v := l.contains tx h
  have hit := l.map h v.1 r (fun _ z => z)
  exact ⟨tq,td,e,stageCount.back m a b w d p₀ (l.stageCount ty o (chartCount.graph h r) hit),
    stageCount.back m a b w d q (l.stageCount ty o h v.2)⟩

theorem stagePreparation.smallAbove
    (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (ob : V.Ordinal β) (bw : V.mem V.omega β) (nw : V.mem n V.omega)
    (c : chartSmall V (V.app L n)) :
    chartSmall V (V.app D n) ∧ V.mem V.omega (V.app D n) := by
  have t := s₃.collapsed.copy.placed.tree.diagram.ranks _ nw
  have b := s₃.collapsed.original.1.2.1 _ nw
  have u := s₃.collapsed.above ob nw _ bw
  have p := s₃.full.2 _ nw
  exact ⟨p.2.1.countable (s₃.collapsed.original.2 _ nw).1 b.2 u t b.1 p.1 c,
    p.2.1.ordinalSub b.2 t b.1 _ u⟩

end IU13B2.Dyadic.InternalTree.Loom
