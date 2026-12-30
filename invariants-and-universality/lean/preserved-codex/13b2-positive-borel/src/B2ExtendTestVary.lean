import B2ExtendTestRelease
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


theorem testContext.release (c : testContext V m X Y U W H)
    (t : V.atPair H D E) (o : V.sub n m) (nw : V.mem n V.omega) :
    rowAssertion V U W H (released V m n U D) (released V m n W E) := by
  have h : ∀ k, V.mem k V.omega → V.sub k m →
      rowAssertion V U W H (released V m k U D) (released V m k W E) := by
    refine V.induct (push m (push U (push W (push H (push D (V.env E))))))
      (fun s => V.sub (s 0) (s 1) → rowAssertion V (s 2) (s 3) (s 4)
        (released V (s 1) (s 0) (s 2) (s 5)) (released V (s 1) (s 0) (s 3) (s 6)))
      (by unfold Sets.sub rowAssertion released tailAgrees; int16410) ?_ ?_
    · exact fun _ => ⟨_,_,t,fun _ e => released.zero c.left e,fun _ e => released.zero c.right e⟩
    intro k _ ih s
    change V.sub (V.succ k) m at s
    have v := s _ (at_top _ _)
    exact (c.existsCol v (ih (fun _ a => s _ (below_top a)))).congr
      (fun _ e => released.more c.left e v) (fun _ e => released.more c.right e v)
  exact h _ nw o

theorem lookupBlock.iff (s : V.Map x n X) (t : V.Map y m X)
    (h : V.sub x y) (l : V.mem a m) : lookupBlock V a n y ↔ V.sub x (V.app y a) := by
  constructor
  · intro q z b
    obtain ⟨i,v,rfl⟩ := s.1 _ b
    obtain ⟨f,d,r,e,w⟩ := q _ v
    rw [map_at t d,frontBlock.value s t h v,map_at t e]
    exact w
  intro q i v
  exact ⟨_,(t.2 _ l).2,_,h _ (s.2 _ v).2,q _ (s.2 _ v).2⟩

end IU13B2.Dyadic.InternalTree.Loom
