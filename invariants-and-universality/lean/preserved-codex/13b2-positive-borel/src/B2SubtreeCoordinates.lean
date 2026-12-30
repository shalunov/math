import B2SubtreeSpan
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


def subtreeTuples (V : ZFCModel.{0}) (b : Bool) (A w s : V.obj) :=
  (∃ n, V.mem n w ∧ V.Map s n A) ∧
  (if b then ∀ i x, V.atPair s i x → ∀ j y, V.atPair s j y → x = y → i = j else s = s)

theorem subtreeTuples.distinct :
    subtreeTuples V true A V.omega f ↔ DistinctFiniteSeed V A f := by
  simp only [subtreeTuples,ite_true]
  constructor
  · rintro ⟨⟨n,w,m⟩,u⟩
    exact ⟨⟨_,w,LevyGraph.of_map m⟩,fun _ _ _ s t => u _ _ s _ _ t rfl⟩
  rintro ⟨⟨n,w,m⟩,l⟩
  exact ⟨⟨_,w,m.map⟩,by rintro i x a j y b rfl; exact l _ _ _ a b⟩

theorem subtreeTuples.plain :
    subtreeTuples V false A V.omega f ↔ ∃ n, V.mem n V.omega ∧ V.Map f n A := by
  simp [subtreeTuples]

theorem subtreeTuples.move {flag : Bool}
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (w : V.mem V.omega X) (a : V.mem A X) (k : V.mem K X) (g : innerFinite V Y)
    (p : ∀ f, V.mem f K ↔ subtreeTuples V flag A V.omega f) :
    ∀ f, V.mem f (V.app j K) ↔ subtreeTuples V flag (V.app j A) V.omega f := by
  have u : relativeTicket V (fun U s => ∀ f, V.mem f U →
      (V.mem f (s 0) ↔ subtreeTuples V flag (s 1) (s 2) f)) := by
    cases flag <;> unfold subtreeTuples
    all_goals repeat' first | apply relativeTicket.each | apply relativeTicket.iff |
      apply relativeTicket.map | apply relativeTicket.both | apply relativeTicket.mem |
      apply relativeTicket.hit | apply relativeTicket.eachEdge | apply relativeTicket.imp |
      apply relativeTicket.eq
  have t : ∀ f, V.mem f Y →
      (V.mem f (V.app j K) ↔ subtreeTuples V flag (V.app j A) (V.app j V.omega) f) :=
    ((innerEmbedding.ofFull e tx ty).read u (push K (push A (V.env V.omega)))
      (by rintro (_|_|i); exact k; exact a; exact w)).mp (fun f _ => p f)
  rw [(actual_selected_omega_fixed e tx ty w).1] at t
  intro f
  refine ⟨fun r => (t _ (ty _ (e.1.2 _ k).1 _ r)).mp r,?_⟩
  intro r
  obtain ⟨n,b,m⟩ := r.1
  exact (t _ (g _ b _ (fixedMapUp (ty _ (e.1.2 _ a).1) m))).mpr r

end IU13B2.Dyadic.InternalTree.Loom
