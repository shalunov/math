import B2InsideCriteria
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


def innerTables (V : ZFCModel.{0}) (X : V.obj) :=
  ∀ n, V.mem n X → ∀ A, V.mem A X → ∃ U, V.mem U X ∧ ∀ s, V.mem s X →
    (V.mem s U ↔ V.Map s n A)

theorem innerTables.rank (h : Inaccessible V η) (v : levels V η H) :
    innerTables V (V.app H η) := by
  intro n w A a
  obtain ⟨U,c⟩ := V.map_space n A
  obtain ⟨P,p⟩ := V.cartesian n A
  refine ⟨U,rank_subset_mem v (rank_power_mem h v (column_product h v w a p)) ?_,
    fun s _ => c s⟩
  intro f t
  apply (V.laws.power_spec _ _).mpr
  intro z b
  have m := (c _).mp t
  obtain ⟨x,l,rfl⟩ := m.1 _ b
  exact (product_entry p _ _).mpr ⟨l,(m.2 _ l).1⟩

theorem innerTables.move (h : innerTables V X) (e : innerEmbedding V X Y j) (w : V.mem x X) :
    innerTables V Y := by
  have t : relativeTicket V (fun X _ => innerTables V X) := by
    unfold innerTables
    repeat' first | apply relativeTicket.map | apply relativeTicket.each | apply relativeTicket.some |
      apply relativeTicket.iff | apply relativeTicket.mem
  exact (e.read t (V.env x) (fun _ => w)).mp h

def innerFinite (V : ZFCModel.{0}) (X : V.obj) :=
  ∀ n, V.mem n V.omega → ∀ f, V.Map f n X → V.mem f X

theorem innerTables.contains (u : innerTables V X) (t : V.isTrans X) (b : innerFinite V X)
    (a : V.mem A X) (w : V.mem n X) (l : V.mem n V.omega) (g : codes V n A U) :
    V.mem U X := by
  obtain ⟨D,d,k⟩ := u _ w _ a
  suffices D = U from this ▸ d
  apply V.laws.ext
  intro s
  rw [g]
  exact ⟨fun z => (k _ (t _ d _ z)).mp z,
    fun m => (k _ (b _ l _ (fixedMapUp (t _ a) m))).mpr m⟩

theorem innerEmbedding.tuples (e : innerEmbedding V X Y j) (l : V.mem n V.omega)
    (w : V.mem n X) (eq : V.app j n = n) (a : V.mem A X) (u : V.mem U X)
    (b : innerFinite V Y) (c : codes V n A U) : codes V n (V.app j A) (V.app j U) := by
  have t : relativeTicket V (fun X s => ∀ f, V.mem f X →
      (V.mem f (s 0) ↔ V.Map f (s 1) (s 2))) := by
    apply relativeTicket.each
    exact (relativeTicket.mem _ _ _).iff (relativeTicket.map _ _ _ _)
  have q : ∀ f, V.mem f Y → (V.mem f (V.app j U) ↔ V.Map f (V.app j n) (V.app j A)) :=
    (e.read t (push U (push n (V.env A))) (by rintro (_|_|i); exact u; exact w; exact a)).mp
      (fun _ _ => c _)
  rw [eq] at q
  intro f
  exact ⟨fun p => (q _ (e.ty _ (e.map.2 _ u).1 _ p)).mp p,
    fun m => (q _ (b _ l _ (fixedMapUp (e.ty _ (e.map.2 _ a).1) m))).mpr m⟩

end IU13B2.Dyadic.InternalTree.Loom
