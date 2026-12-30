import B2ChartRegular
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


/-- The old copy-game interface, instantiated on this collapse and its
    exact total attempt tree. This discriminates its rank from the rank
    on positions of the alternative whole-map game. -/
def chartRequest {V : ZFCModel.{0}} (q : copyRequest V) (L I J f E π : V.obj) :=
  q.order = V.app f I ∧ q.enumeration = E ∧ q.arrows = V.app f J ∧
  q.stages = V.app f L ∧ q.root = π ∧ q.target = V.app L V.empty ∧ properDiagram q ∧
  (∀ x, V.mem x q.attempts ↔ ActualAttemptNode V V.omega V.empty q.order E q.arrows π q.target x) ∧
  (OriginalGoodAttemptLimit V q.stages q.order π q.target ∨
    ∃ θ r, V.Ordinal θ ∧ V.Map r q.attempts θ ∧
      ∀ x y, V.mem x q.attempts → V.mem y q.attempts → V.atPair q.edges x y →
        V.mem (V.app r x) (V.app r y))

theorem chartCopy.request (c : chartCopy V L I J U F P A T f π R)
    (e : chartEnum V (V.app f L) T E) : ∃ q : copyRequest V, chartRequest q L I J f E π := by
  obtain ⟨D,Z,x,y,t⟩ := c.attempts e
  have h := c.placed
  have u := h.hull.naturals h.stages h.values h.tree.levels
  have w : copyGameDiagram V (V.app f I) E (V.app f J) (V.app f L) π (V.app L V.empty) D Z :=
    ⟨fun _ m => (x _).mp m,fun _ _ a b => (y _ _).trans
      ⟨fun l => l.2.2,fun l => ⟨a,b,l⟩⟩,⟨_,u.1⟩,e.total,e.unique,
      ⟨T,fun i z => (e.2 i z).1⟩,c.rootMap.1⟩
  let q : copyRequest V := ⟨_,_,_,_,_,_,_,_,w,⟨_,h.diag⟩,h.hull.forward h.order h.tree.forward⟩
  have p : properDiagram q :=
    ⟨h.hull.transitive h.order h.tree.trans,e.index,c.rootMap⟩
  exact ⟨q,rfl,rfl,rfl,rfl,rfl,rfl,p,x,t⟩


end IU13B2.Dyadic.InternalTree.Loom
