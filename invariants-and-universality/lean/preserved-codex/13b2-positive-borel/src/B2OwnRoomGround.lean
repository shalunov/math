import B2OwnRoomAbove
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

structure arenaSetup (a : issuedArena G a₀ ξ) (D i J K F A f : V.obj) : Prop where
  room : ∃ χ H K₀ Y η, axisHeights V δ ξ χ H K₀ Y η ∧ V.mem K η ∧ D = V.app H χ
  pin : storedCut V D D i δ a₀.H a.κ a.ρ
  start : ∀ x, V.mem x D → V.app i x = x
  data : roundData G a₀ D a.κ a.c a.Z₂ a.q a.Z₀ a.G₁ a.W₁ a.Z₁ a.d
    a.X ξ a.γ a.H a.A a.j a.i a.τ a.W a.A₀ a.B₀ a.b a.B a.K a.L a.Q
  plan : planIn V D (V.app a₀.H δ) a.T a.E (boardStart V) J K F A f
  lengths : V.mem a.d D
  menuFirst : V.mem a.S₁ D
  menuNext : V.mem a.S₂ D

theorem issuedArena.setup (a : issuedArena G a₀ ξ) :
    ∃ D i J K F A f, arenaSetup a D i J K F A f := by
  obtain ⟨J,K,F,A,f,p⟩ := a.plan
  obtain ⟨χ,H,K₀,Y,η,h,s,q⟩ :=
    a.aboveAll [V.app a₀.H δ,a.T,a.E,J,K,F,A,f,a.d,a.S₁,a.S₂,a.X,ξ,a.j,a.K,a.L,a.Q]
  obtain ⟨i,u,e⟩ := a.initial h s
  have g := s.chart h.size.1.1 h.levelsOk
  refine ⟨_,_,_,_,_,_,_,⟨_,_,_,_,_,h,(q K (by simp)).2 p.bound,rfl⟩,u,e,
    ⟨a.codes,g,a.woodin,a.book,a.read,fun x y _ _ => a.contest.base x y,?_,?_,?_,?_,?_,?_⟩,
    ⟨p,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals exact (q _ (by simp)).1

end IU13B2.Dyadic.InternalTree.Loom
