import B2EarlierOpening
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


def earlierPower (V : ZFCModel.{0}) (Y K P : V.obj) :=
  ∀ d, V.mem d Y → (V.mem d P ↔ V.sub d K)

def earlierTable (V : ZFCModel.{0}) (Y K I E : V.obj) :=
  ∃ P, V.mem P Y ∧ ∃ Q, V.mem Q Y ∧
    earlierPower V Y K P ∧ earlierPower V Y I Q ∧ V.Map E P Q

theorem earlierTable.ticket (V : ZFCModel.{0}) (i j k : Nat) :
    relativeTicket V (fun Y s => earlierTable V Y (s i) (s j) (s k)) := by
  unfold earlierTable earlierPower
  repeat' first | apply relativeTicket.map | apply relativeTicket.sub |
    apply relativeTicket.mem | apply relativeTicket.both | apply relativeTicket.some |
    apply relativeTicket.each | apply relativeTicket.iff

theorem earlierTable.rank (h : Inaccessible V η) (v : levels V η W)
    (k : V.mem K (V.app W η)) (i : V.mem I (V.app W η))
    (m : V.Map E (V.power K) (V.power I)) : earlierTable V (V.app W η) K I E :=
  ⟨_,rank_power_mem h v k,_,rank_power_mem h v i,fun _ _ => V.laws.power_spec _ _,
    fun _ _ => V.laws.power_spec _ _,m⟩

theorem earlierTable.table (p : earlierTable V Y K I E) (t : V.isTrans Y)
    (k : V.mem K Y) (i : V.mem I Y) (e : V.mem E Y) : subtreeTable V Y K I E := by
  obtain ⟨P,u,Q,v,a,b,m⟩ := p
  have r {A D} (w : V.mem D Y) (d : earlierPower V Y A D) : subtreePower V Y A D := by
    intro x
    exact ⟨fun l => ⟨t _ w _ l,(d _ (t _ w _ l)).mp l⟩,fun l => (d _ l.1).mpr l.2⟩
  exact ⟨e,k,i,_,_,r u a,r v b,m⟩

def earlierProduct (V : ZFCModel.{0}) (A D : V.obj) :=
  (∀ z, V.mem z D → ∃ i j, z = V.ordered i j ∧ V.mem i A ∧ V.mem j A) ∧
    ∀ i, V.mem i A → ∀ j, V.mem j A → V.atPair D i j

theorem earlierProduct.iff : earlierProduct V A D ↔ V.Product A A D := by
  constructor
  · intro h z
    constructor
    · intro m
      obtain ⟨i,j,r,u,v⟩ := h.1 _ m
      exact ⟨i,j,u,v,r⟩
    rintro ⟨i,j,u,v,rfl⟩
    exact h.2 _ u _ v
  intro h
  refine ⟨?_,fun i a j b => (product_entry h _ _).mpr ⟨a,b⟩⟩
  intro z m
  obtain ⟨i,j,u,v,r⟩ := (h _).mp m
  exact ⟨i,j,r,u,v⟩

theorem earlierProduct.ticket (V : ZFCModel.{0}) (i j : Nat) :
    relativeTicket V (fun _ s => earlierProduct V (s i) (s j)) := by
  unfold earlierProduct
  repeat' first | apply relativeTicket.atPair | apply relativeTicket.mem |
    apply relativeTicket.inside | apply relativeTicket.unpair | apply relativeTicket.both

end IU13B2.Dyadic.InternalTree.Loom
