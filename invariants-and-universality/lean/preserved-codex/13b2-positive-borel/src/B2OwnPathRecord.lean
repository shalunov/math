import B2OwnPathResult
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

variable {p₂ k₂ u₂ v₂ N₂ m₂ B₂ R₄ H₂ g₁ g₂ j₂ C₂ E₂ W₂ W₃ : V.obj}

variable {w₁ : V.obj}
variable {h₁ : pathNow a₂ D J X j θ n x y M₁ J₁ R}
variable {st : chosenStep a₂ D X j θ n x y R m ν p ℓ B k g₁ w w₁ e E X₂ j₂ μ Y}

/-- The nine set entries at the start of a round. -/
structure turnState (V : ZFCModel.{0}) where
  X : V.obj
  j : V.obj
  θ : V.obj
  n : V.obj
  x : V.obj
  y : V.obj
  M : V.obj
  J : V.obj
  R : V.obj

/-- The predecessor address and arrows for the two legs, and the data
    visible on the retained odd stage. -/
structure turnRecord (V : ZFCModel.{0}) where
  p : V.obj
  e : V.obj
  E : V.obj
  w : V.obj
  t : V.obj
  B : V.obj
  k : V.obj
  g : V.obj
  l : V.obj

def turnRecord.row (b : turnRecord V) := historyRow V b.B b.k b.g b.t b.l

def turnState.position (s : turnState V) :=
  boardPoint V V.empty s.n s.x s.y s.M s.J

def turnState.live (a : issuedArena G a₀ ξ) (D J : V.obj) (s : turnState V) :=
  pathNow a D J s.X s.j s.θ s.n s.x s.y s.M s.J s.R

def turnState.start (a : issuedArena G a₀ ξ) (D i : V.obj) : turnState V :=
  ⟨D,i,a.ρ,V.empty,V.empty,V.empty,V.empty,V.empty,V.empty⟩

structure turnLink (a : issuedArena G a₀ ξ) (D f : V.obj) (s t : turnState V) (b : turnRecord V) : Prop where
  time : t.n = V.succ s.n
  input : inkStep V s.n s.x t.x
  output : inkStep V s.n s.y t.y
  foot : t.R = recordAdd V s.R s.n b.row
  length : V.mem b.l V.omega
  visible : V.sub b.l s.n
  first : V.mem s.θ b.w
  low : V.mem b.w δ
  mark : ∃ m, pathMarker a D s.X s.j s.n s.x s.y s.R m b.p b.l b.B b.k b.g b.w b.t b.e b.E
  back : widthStep V s.X b.B t.X b.E b.t (fun z => b.l ≠ V.empty → V.mem z b.w)
  side : storedCut V D b.B b.k δ a₀.H a.κ a.ρ
  route : ∀ z, V.mem z D → V.app t.j z = V.app b.E (V.app s.j z)
  trace : finiteRun V (V.app t.j (V.app a₀.H δ)) (V.app t.j a.T) (V.app t.j a.E) (V.app t.j f)
    (V.app b.E s.position) t.position

theorem chosenStep.low
    (st : chosenStep a₂ D X j θ n x y R m ν p ℓ B k g₁ w w₁ e E X₂ j₂ μ Y) :
    V.mem w δ := by
  rcases st.mark with ⟨_,_,_,rfl,_⟩|⟨l,_⟩
  · exact st.held.below
  exact a₂.woodin.1.1.1.1 _ st.held.below _ l

end IU13B2.Dyadic.InternalTree.Loom
