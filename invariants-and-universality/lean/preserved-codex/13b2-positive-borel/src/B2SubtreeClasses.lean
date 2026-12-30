import B2SubtreeTest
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


def subtreeCode (V : ZFCModel.{0}) (A K E f s : V.obj) :=
  ∃ D B, V.atPair E D B ∧ V.mem s B ∧ V.sub D K ∧ V.Map f D A

def subtreeRoster (V : ZFCModel.{0}) (A I K E W : V.obj) :=
  (∀ z, V.mem z W → ∃ f s, z = V.ordered f s ∧ V.mem f A ∧ V.mem s I) ∧
    ∀ f, V.mem f A → ∀ s, V.mem s I → (V.atPair W f s ↔ subtreeCode V A K E f s)

theorem subtreeRoster.move (u : subtreeRoster V A I K E W)
    (e : innerEmbedding V X Y j) (a : V.mem A X) (i : V.mem I X) (k : V.mem K X)
    (b : V.mem E X) (w : V.mem W X) :
    subtreeRoster V (V.app j A) (V.app j I) (V.app j K) (V.app j E) (V.app j W) := by
  have r : relativeTicket V (fun _ s => subtreeRoster V (s 0) (s 1) (s 2) (s 3) (s 4)) := by
    unfold subtreeRoster subtreeCode
    repeat' first | apply relativeTicket.atPair | apply relativeTicket.map | apply relativeTicket.sub |
      apply relativeTicket.mem | apply relativeTicket.both | apply relativeTicket.iff |
      apply relativeTicket.inside | apply relativeTicket.unpair | apply relativeTicket.anyEdge
  exact (e.read r (push A (push I (push K (push E (V.env W)))))
    (by rintro (_|_|_|_|n); exact a; exact i; exact k; exact b; exact w)).mp u

theorem subtreeLow.roster (u : subtreeLow a₁)
    (v : levels V η W') (h : Inaccessible V η) (p : A = V.app W' η) :
    subtreeRoster V A a₁.I a₁.K a₁.E₁ a₁.W₀ := by
  subst A
  constructor
  · intro z w
    obtain ⟨f,s,D,B,_,i,m,_,_,rfl⟩ := (a₁.edge.reps z).mp w
    have cl := fixedClosed.rank h v (V.pair f f)
    refine ⟨_,_,rfl,cl.2 _ u.tuples _ (by exact (V.laws.pair_spec _ _ _).mpr (.inl rfl)) ?_ ?_,i⟩
    · intro z l
      obtain ⟨x,y,d,t,r⟩ := m.2.1 _ l
      exact ⟨_,_,r,m.1 _ d,t⟩
    intro x y l k b r eq
    subst k
    exact (map_at m.2.map r).symm.trans (map_at m.2.map l)
  intro f _ s i
  constructor
  · intro t
    obtain ⟨g,b,D,B,_,_,m,r,v,p⟩ := (a₁.edge.reps _).mp t
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) p
    exact ⟨_,_,r,v,m.1,m.2.map⟩
  rintro ⟨D,B,r,v,d,m⟩
  have l : PartialFunctionOn V a₁.K (V.app W' η) f D := ⟨d,LevyGraph.of_map m⟩
  exact (a₁.edge.reps _).mpr ⟨_,_,_,_,(a₁.edge.partials _).mpr ⟨_,l⟩,i,l,r,v,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
