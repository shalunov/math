import B2OwnBoundCodes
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

theorem turnLink.word (u : turnLink a₂ D f s₂ s₃ b₂)
    (r : arenaSetup a₂ D i J K F A f)
    (a : turnState.live a₂ D J s₂) (b : turnState.live a₂ D J s₃) : V.mem b₂.g b₂.B := by
  have i : V.mem s₂.n s₃.n := u.time.symm ▸ at_top V s₂.n
  obtain ⟨B,_,_,_,_,_,_,e,_,_,_,v⟩ := pathNow.prior b _ i
  obtain ⟨l,_,z,_⟩ := historyRow.inj (((u.entries a).1).symm.trans e)
  rw [l,z]
  have t := v.odd.path.target
  have h := t _ (v.odd.path.arrow.1.2 _ r.data.rows).1 _ v.line.1
  exact (sharp_ambient_ordered_mem_fields t (sharp_ambient_ordered_mem_fields t h).1).1

theorem turnLink.forth (u : turnLink a₂ D f s₂ s₃ b₂)
    (a : turnState.ready a₂ D J Z s₂) (d : turnRoom V D Z)
    (target : V.mem b₂.B Z) (ret : V.mem b₂.E Z) : V.mem b₂.e Z := by
  obtain ⟨_,h⟩ := u.mark
  rcases h with h|⟨_,B,k,g,w,l,_,_,v,t,_,z,_⟩
  · exact h.2.2.2.2.symm ▸ ret
  obtain ⟨_,_,_,_,_,_,_,e,_,_,_,r⟩ := pathNow.prior a.1 _ v
  have c := a.2.1.2 _ v _ _ _ _ _ e
  have m := (d.contains r.odd c).1
  rw [←(historyRow.inj (t.symm.trans e)).1] at m
  exact d.graph _ _ _ m target z.arrow.1

theorem turnLink.fits (u : turnLink a₂ D f s₂ s₃ b₂)
    (r : arenaSetup a₂ D i J K F A f) (d : turnRoom V D Z)
    (a : turnState.ready a₂ D J Z s₂) (b : turnState.live a₂ D J s₃) :
    turnState.ready a₂ D J Z s₃ ∧ (V.mem b₂.p V.omega → V.mem b₂.code Z) := by
  have h := u.nextSmall r a.2.1 a.1 b
  obtain ⟨m,k⟩ := d.contains u.side (u.bound r a.2.1)
  have dn := d.trans _ d.root _ u.side.path.height
  have s : V.mem b₂.row Z :=
    d.fields m k (d.trans _ m _ (u.word r a.1 b)) (d.trans _ dn _ (u.labelBound a.1 b))
      (d.trans _ d.nat _ u.length)
  refine ⟨⟨b,h,?_⟩,fun p => ?_⟩
  · rw [u.foot]
    exact d.insert _ _ a.2.2 (d.pair _ _ (d.trans _ d.nat _ (pathNow.state a.1).time) s)
  have q := d.graph _ _ _ (d.contains (pathNow.cut a.1) a.2.1.1).1
    (d.contains (pathNow.cut b) h.1).1 u.back.arrow.1
  exact d.fields (d.trans _ d.nat _ p) (u.forth a d m q) q (d.trans _ dn _ u.low) s

end IU13B2.Dyadic.InternalTree.Loom
