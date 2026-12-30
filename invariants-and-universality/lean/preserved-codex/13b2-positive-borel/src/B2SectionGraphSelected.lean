import B2SectionGraphActual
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


variable {s₁ : returnData V} {C g₁ : V.obj}
variable (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
variable (kw : V.mem k V.omega) (nw : V.mem n V.omega) (mw : V.mem m V.omega)
variable (lt : V.atPair I k n) (ar : StageArrow V J k n j)
variable (u₁ : stageMediator V (V.app Q k) X (V.app D k) u (V.app R k) c)
    (u₂ : stageMediator V (V.app Q m) Y (V.app D m) v₀ (V.app R m) e)
variable (a₀' : sameLower s₁ X (V.app j (V.app D k)) b Y (V.app D m) e C μ ℓ η A' T' p i' g₁)
variable (eq : ∀ z, V.mem z X → V.app b z = V.app j (V.app c z))
variable (names : V.mem (V.app e s₁.I) A)

include s₃ kw nw mw lt ar u₁ u₂ a₀' eq names in

theorem stagePreparation.labelRows
    (r₀ : representedSegment V T' g₁ (V.app D n) (V.app Q n) (V.app R n) Z t₀)
    (v : NominalSpan V (V.app D k) (V.app j (V.app D k)) j (V.app e s₁.I))
    (fx : ∀ a, V.mem a (V.app Q k) → V.app i' a = a)
    (cl : ∀ l, V.mem l A → V.mem l (V.app e s₁.I) → V.atPair H (V.app f l) (V.app v₀ (V.app f l))) :
    sectionRows V (V.app Q n) (V.app Q k) (V.app Q m) (V.app i' u) H t₀ := by
  have cp := s₃.collapsed.copy
  have h := cp.placed
  have adj := h.tree.diagram.admissible _ _ _ kw nw (.inr lt) ar
  have cut := h.tree.diagram.ranks _ kw _ (s₃.full.2 _ kw).1
  have d := a₀'.span
  have take {g} (ga : V.mem g A) (gd : V.mem g (V.app D k)) :
      ∃ z, V.mem z T' ∧ V.atPair (V.app i' u) (V.app f g) z ∧ V.app g₁ z = V.app j g := by
    obtain ⟨m₁,j₁⟩ := s₃.pulled kw u₁ ga gd
    have q₁ := (s₃.touch kw ga).mpr gd
    have f₁ := (d.arrows _ m₁).trans (eq _ m₁)
    rw [j₁] at f₁
    refine ⟨_,(d.forward.map.2 _ m₁).1,?_,f₁⟩
    have r := (d.forward.readPair u₁.graph.inside.1 (u₁.graph.target _ u₁.graph.small.1 _ q₁)
      m₁).mpr (u₁.graph.arrow.1.2 _ q₁).2
    rwa [fx _ q₁] at r
  intro x y xy xq
  obtain rfl := map_at r₀.lift.1 xy
  have ym := d.strict.trans _ r₀.inside _ (r₀.lift.1.2 _ xq).1
  have q := (s₃.small.2 _ nw).1
  rw [h.read nw] at q
  have w := (cp.nodes _ nw).lands h.hull
    (h.hull.trans (h.nodes nw) (h.tree.diagram.ranks _ nw) _ q _ xq)
  have z := (d.returnMap.map.2 _ ym).1
  rw [r₀.read _ xq] at z
  obtain ⟨g,ga,gd,r⟩ := h.hull.selectedRow h.choice (s₃.member kw).1 names
    (h.issued kw nw ar) adj.1 cut v w.1 z
  obtain ⟨u',m₀,q₂,f₁⟩ := take ga gd
  have q₁ := (s₃.touch kw ga).mpr gd
  rcases r with r|⟨l,la,ls,r,pr⟩
  · have y₁ := d.returnMap.inj _ _ m₀ ym ((f₁.trans r).trans (r₀.read _ xq).symm)
    exact .inl ⟨_,q₁,y₁ ▸ q₂⟩
  have b₀ := a₀'.data.selected.names
  have ld := u₂.full _ (u₂.lift.1.2 _ b₀).1 _ ls
  obtain ⟨m₂,y₂⟩ := s₃.pulled mw u₂ la ld
  have l₀ := (u₂.lift.mem_iff m₂ b₀).mp (by rwa [y₂])
  have b₂ := a₀'.data.lower.bridge
  obtain ⟨u₀,z₀⟩ := a₀'.after _ (b₂.target _ (b₂.arrow.1.2 _ b₂.small).1 _ (b₂.cover _ l₀))
  refine .inr ⟨_,q₁,_,(s₃.touch mw la).mpr ld,_,q₂,_,cl _ la ls,?_⟩
  apply d.returnMap.takeValue m₀ u₀ ym
  · rwa [f₁,z₀,y₂,r₀.read _ xq]
  rwa [f₁,z₀,y₂,r₀.read _ xq]

end IU13B2.Dyadic.InternalTree.Loom
