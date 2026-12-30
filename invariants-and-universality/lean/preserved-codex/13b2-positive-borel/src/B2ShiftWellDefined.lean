import B2ShiftStrictGap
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

theorem splitCopy.unique {a : localMove V δ W H κ ℓ θ R Y j A}
    {b : localMove V δ W H κ ℓ θ R Y j B}
    (t : splitCopy a b π σ τ) (l : V.Map L a.T b.T)
    (eq : ∀ g s, V.mem (V.ordered g s) a.W₀ →
      V.app L (V.app a.q (V.ordered g s)) = V.app b.q (V.ordered (V.app π g) (V.app σ s))) :
    L = τ := by
  apply V.map_ext l t.elementary.1
  intro x m
  obtain ⟨w,u,rfl⟩ := a.edge.onto _ m
  obtain ⟨g,s,_,_,_,_,_,_,_,rfl⟩ := (a.edge.reps _).mp u
  exact (eq _ _ u).trans (t.reps _ _ u).2.2.2.symm

theorem splitCopy.readBoth {a : localMove V δ W H κ ℓ θ R Y j A}
    {b : localMove V δ W H κ ℓ θ R Y j B}
    (t : splitCopy a b π σ τ) (g s g' s' : V.obj)
    (r : V.mem (V.ordered g s) a.W₀) (r' : V.mem (V.ordered g' s') a.W₀)
    (bit : Bool) :
    ShortExtenderRead V b.E₂ (V.ordered (V.app π g) (V.app σ s))
      (V.ordered (V.app π g') (V.app σ s')) bit ↔
    ShortExtenderRead V a.E₂ (V.ordered g s) (V.ordered g' s') bit := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,c⟩ := actual_aligned_chosen a.issuer
    a.before a.after a.step.1 a.edge
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,d⟩ := actual_aligned_chosen b.issuer
    b.before b.after b.step.1 b.edge
  obtain ⟨_,_,w,z⟩ := t.reps _ _ r
  obtain ⟨_,_,w',z'⟩ := t.reps _ _ r'
  rw [d.atomic _ _ w w',c.atomic _ _ r r',← z,← z']
  have x₁ := (a.edge.map.2 _ r).1
  have y₁ := (a.edge.map.2 _ r').1
  cases bit
  · exact t.elementary.mem_iff x₁ y₁
  exact ⟨t.elementary.2.1 _ _ x₁ y₁,congrArg (V.app τ)⟩

theorem shiftMount.rebase {a : localMove V δ a₀.H Z κ ℓ θ R Y j A}
    (p : shiftMount a₀ Q m κ μ N Z θ A ℓ R Y j F a)
    (bx : V.mem B (V.app a₀.H δ)) (tb : V.isTrans B) (kb : V.mem κ B) :
    ∃ b : localMove V δ a₀.H Z κ ℓ θ R Y j B, shiftMount a₀ Q m κ μ N Z θ B ℓ R Y j F b := by
  have h := a.issuer
  have w : NominalIssuer V δ a₀.H Z κ ℓ θ B R Y j :=
    ⟨h.h,h.v,h.kδ,h.ωκ,h.kell,h.ellδ,h.θo,h.δθ,h.r,h.ty,h.el,h.fixed,h.jump,
      h.inside,h.agree,bx,_,kb⟩
  obtain ⟨b⟩ := choose_local_move w tb
  exact ⟨b,kb,p.absent,p.present,p.late,(b.jumps kb).2.1 _ p.late,p.code,p.old⟩

end IU13B2.Dyadic.InternalTree.Loom
