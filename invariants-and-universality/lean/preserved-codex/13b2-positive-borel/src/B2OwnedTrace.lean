import B2OwnedDomains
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


/-- E need not be an element of X. Its domain is precisely the subsets
of K available in X, and the short map reads every output. -/
structure ownedTable (V : ZFCModel.{0}) (X A f K I E : V.obj) : Prop where
  input : V.mem K A
  total : ∃ P, subtreePower V X K P ∧ V.Map E P (V.power I)
  small : ∀ u, V.mem u X → V.sub u K → V.mem u A
  read : seedReading V f I E

theorem subtreeTable.refocus
    (t : subtreeTable V Q K I E) (seed : seedReading V j I E)
    (k : V.mem K A) (small : ∀ u, V.mem u X → V.sub u K → V.mem u A)
    (before : ∀ u, V.mem u Q → V.sub u K → V.mem u A)
    (left : V.sub A X) (right : V.sub A Q)
    (m : V.Map j Q B) (r : V.Map f A T)
    (eq : ∀ x, V.mem x A → V.app f x = V.app j x) :
    ownedTable V X A f K I E := by
  obtain ⟨P,D,p,d,g⟩ := t.total
  have a : subtreePower V X K P := by
    intro x
    rw [p]
    exact ⟨fun ⟨q,l⟩ => ⟨left _ (before _ q l),l⟩,fun ⟨x,l⟩ => ⟨right _ (small _ x l),l⟩⟩
  refine ⟨k,⟨P,a,fixedMapUp (fun z l => (V.laws.power_spec _ _).mpr ((d z).mp l).2) g⟩,small,?_⟩
  intro U Z h
  obtain ⟨x,z⟩ := (p _).mp (pair_domain g h).1
  have u := before _ x z
  obtain ⟨y,w,b⟩ := seed _ _ h
  refine ⟨_,(r.2 _ u).2,?_⟩
  rwa [eq _ u,map_at m w]

end IU13B2.Dyadic.InternalTree.Loom
