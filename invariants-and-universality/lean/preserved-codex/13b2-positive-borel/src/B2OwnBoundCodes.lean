import B2OwnBoundRoom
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


variable {J₁ U₁ E₁ C₁ R₁ F₁ A₁ L₀ L₁ D₀ D₁ E₀ W₀ R₀ : V.obj}
variable {a₂ : issuedArena G a₀ ξ}

variable {M₁ M₂ J₂ x₁ y₁ X₁ X₂ O₁ O₂ R₂ : V.obj}
variable {s₁ : arenaSetup a₂ D i J K F A f}

variable {s₂ s₃ s₄ : turnState V} {b₂ b₃ b₄ : turnRecord V} {bit : Prop}

def turnState.code (s : turnState V) :=
  historyRow V s.X s.j s.θ s.position s.R

def turnRecord.code (b : turnRecord V) :=
  historyRow V b.p b.e b.E b.w b.row

theorem turnState.inj (e : s₂.code = s₃.code) : s₂ = s₃ := by
  obtain ⟨a,b,c,h,d⟩ := historyRow.inj e
  obtain ⟨_,i,j,k,l,m⟩ := boardPoint.inj h
  cases s₂
  cases s₃
  simp only at a b c d i j k l m
  congr

theorem turnRecord.inj (e : b₂.code = b₃.code) : b₂ = b₃ := by
  obtain ⟨a,b,c,d,h⟩ := historyRow.inj e
  obtain ⟨i,j,k,l,m⟩ := historyRow.inj h
  cases b₂
  cases b₃
  simp only at a b c d i j k l m
  congr

theorem turnRoom.fields (r : turnRoom V D Z)
    (a : V.mem x Z) (b : V.mem y Z) (c : V.mem z Z)
    (d : V.mem u Z) (e : V.mem v Z) : V.mem (historyRow V x y z u v) Z :=
  r.pair _ _ a (r.pair _ _ b (r.pair _ _ c (r.pair _ _ d e)))

theorem turnRoom.contains (r : turnRoom V D Z) (h : storedCut V D X j δ H κ ρ)
    (z : V.AtMost X D) : V.mem X Z ∧ V.mem j Z := by
  have m := r.small _ z h.path.target ⟨_,h.level⟩
  exact ⟨m,r.graph _ _ _ r.root m h.path.arrow.1⟩

theorem turnRoom.zero (r : turnRoom V D Z) : V.mem V.empty Z :=
  r.trans _ r.nat _ V.laws.infinity.1.1

def turnState.ready (a : issuedArena G a₀ ξ) (D J Z : V.obj) (s : turnState V) :=
  turnState.live a D J s ∧ s.small D ∧ V.mem s.R Z

theorem turnState.fits (s : turnState.ready a₂ D J Z s₂)
    (r : arenaSetup a₂ D i J K F A f) (u : turnRoom V D Z) : V.mem s₂.code Z := by
  have h := pathNow.cut s.1
  obtain ⟨a,b⟩ := u.contains h s.2.1.1
  have p : V.mem s₂.position s₂.X :=
    h.path.target _ (h.path.arrow.1.2 _ r.plan.region).1 _ (pathNow.state s.1).valid
  obtain ⟨_,_,_,l,_⟩ := r.step s.1 False
  exact u.fields a b (u.trans _ (u.trans _ u.root _ h.path.height) _
    (h.path.root.large.1.1.1 _ l.low _ l.first)) (u.trans _ a _ p) s.2.2

end IU13B2.Dyadic.InternalTree.Loom
