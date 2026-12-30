import B2OwnBoundSplit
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

variable {a₄ : V.obj → turnState V} {b₅ : V.obj → turnRecord V}

def deskSpace (a : issuedArena G a₀ ξ) (D J Z X : V.obj) :=
  ∀ q, V.mem q X ↔ turnDesk a D J Z q

structure deskRead (V : ZFCModel.{0}) (X N L R : V.obj) : Prop where
  time : V.Map N X V.omega
  input : V.Map L X (C V)
  output : V.Map R X (C V)
  read : ∀ (s : turnState V) (v : V.obj), V.mem (V.ordered s.code v) X →
    V.app N (V.ordered s.code v) = s.n ∧ V.app L (V.ordered s.code v) = s.x ∧
      V.app R (V.ordered s.code v) = s.y

def deskArrows (a : issuedArena G a₀ ξ) (D f X Y : V.obj) (bit : Prop) :=
  V.Rel X X Y (fun q q' => turnMove a D f q q' bit)

theorem deskSpace.base (u : deskSpace a₂ D J Z X)
    (r : arenaSetup a₂ D i J K F A f) (d : turnRoom V D Z) :
    V.mem (turnOrigin a₂ D i) X :=
  (u _).mpr ⟨_,_,⟨r.startLive,turnState.startSmall _ _ _,d.zero⟩,d.zero,rfl⟩

theorem deskSpace.targets (u : deskSpace a₂ D J Z X)
    (v : V.mem (V.ordered s₂.code p) X) : turnState.ready a₂ D J Z s₂ := by
  obtain ⟨t,_,h,_,e⟩ := (u _).mp v
  exact (turnState.inj (ordered_inj e).1).symm ▸ h

theorem deskArrows.legal (z : deskArrows a₂ D f X Y bit)
    (r : arenaSetup a₂ D i J K F A f) (d : turnRoom V D Z)
    (u : deskSpace a₂ D J Z X) (l : deskRead V X N L R) :
    legalInk V X N L R Y bit := by
  constructor
  · intro q v
    obtain ⟨s,v₀,a,b,rfl⟩ := (u q).mp v
    obtain ⟨t,c,o,m,k,h⟩ := r.advance d a bit
    have w := (u _).mpr ⟨_,_,o,m,rfl⟩
    exact ⟨_,w,(z.2 _ _ v w).mpr ⟨_,_,_,_,rfl,rfl,k,h⟩⟩
  intro q q' a b c
  obtain ⟨s,t,w,v,rfl,rfl,h,y⟩ := (z.2 _ _ a b).mp c
  obtain ⟨g₀,g₁,g₂⟩ := l.read _ _ a
  obtain ⟨k₀,k₁,k₂⟩ := l.read _ _ b
  unfold nextInk
  rw [g₀,g₁,g₂,k₀,k₁,k₂]
  exact ⟨h.time,⟨h.input.1,y⟩,h.output.1⟩

end IU13B2.Dyadic.InternalTree.Loom
