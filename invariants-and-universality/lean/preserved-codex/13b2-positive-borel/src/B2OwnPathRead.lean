import B2OwnPathActual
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

theorem arenaSetup.level (r : arenaSetup a₂ D i J K F A f)
    (x y : V.obj) (w : V.mem n V.omega) :
    V.mem (V.app (sectionLevels V a₂.X x y) n) D := by
  obtain ⟨χ,H,K₀,Y,η,a,_,a₁⟩ := r.room
  obtain ⟨_,_,_,_,_,m⟩ := a.room.words a.target (a₂.contest.base x y)
  have y₀ := (m _ w).2
  have b := a.size.1.1
  rw [← a.levelsOk.agree a.room.rank.levelsOk b (below_top a.high) (below_top a.room.lower)] at y₀
  rw [a₁]
  exact a.levelsOk.mono b (at_top _ _) (b.1 _ a.high _ a.room.lower) _ y₀

theorem turnLink.read (u : turnLink a₂ D f s₂ s₃ b₂)
    (r : arenaSetup a₂ D i J K F A f)
    (hx : MatchesWord V x s₂.x s₂.n) (hy : MatchesWord V y s₂.y s₂.n) (l : b₂.l ≠ V.empty) :
    V.mem b₂.g (V.app b₂.k (V.app (sectionLevels V a₂.X x y) b₂.l)) := by
  obtain ⟨m,h⟩ := u.mark
  rcases h with ⟨p,_⟩|⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,a,b,w⟩
  · exact (l p).elim
  exact oddWord.readSection u.side a₂.codes.large r.data.x (r.level x y u.length) u.length
    (a.rewriteOf (fun _ p => (hx _ p).symm) u.visible)
    (b.rewriteOf (fun _ p => (hy _ p).symm) u.visible) w

theorem turnLink.skip (u : turnLink a₂ D f s₂ s₃ b₂) (z : b₂.l = V.empty) :
    b₂.B = s₂.X ∧ b₂.k = s₂.j ∧ b₂.w = b₂.t ∧ b₂.e = b₂.E := by
  obtain ⟨m,h⟩ := u.mark
  rcases h with ⟨_,p⟩|⟨_,_,_,_,_,_,_,_,_,_,t,_⟩
  · exact p
  exact (V.laws.empty_spec _ (z ▸ t)).elim

end IU13B2.Dyadic.InternalTree.Loom
