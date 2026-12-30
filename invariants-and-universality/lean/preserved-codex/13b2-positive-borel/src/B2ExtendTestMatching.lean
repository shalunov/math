import B2ExtendTestLookup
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


def lookupBlock (V : ZFCModel.{0}) (a n s : V.obj) :=
  ∀ k, V.mem k n → lookupEntry V a k s

theorem testContext.matching (c : testContext V m X Y U W H)
    (l : V.mem a m) (nw : V.mem n V.omega)
    (b : ∀ k, V.mem k n → rowAssertion V U W H (lookupEntry V a k) (lookupEntry V a k)) :
    rowAssertion V U W H (lookupBlock V a n) (lookupBlock V a n) := by
  have h : ∀ t, V.mem t V.omega → V.sub t n →
      rowAssertion V U W H (lookupBlock V a t) (lookupBlock V a t) := by
    refine V.induct (push n (push a (push U (push W (V.env H)))))
      (fun s => V.sub (s 0) (s 1) → rowAssertion V (s 3) (s 4) (s 5)
        (lookupBlock V (s 2) (s 0)) (lookupBlock V (s 2) (s 0)))
      (by unfold Sets.sub rowAssertion lookupBlock lookupEntry; int16410) ?_ ?_
    · intro _
      have p (x : V.obj) : testAt V true (V.app x a) (V.app x a) ↔ lookupBlock V a V.empty x :=
        ⟨fun _ _ e => (V.laws.empty_spec _ e).elim,fun _ => rfl⟩
      exact (c.atomic l l true).congr (fun _ _ => p _) (fun _ _ => p _)
    intro k _ ih s
    change V.sub (V.succ k) n at s
    have p (x : V.obj) : (lookupBlock V a k x ∧ lookupEntry V a k x) ↔
        lookupBlock V a (V.succ k) x := by
      constructor
      · intro g i v
        rcases (V.mem_succ _ _).mp v with y|rfl
        · exact g.1 _ y
        exact g.2
      exact fun g => ⟨fun _ t => g _ (below_top t),g _ (at_top _ _)⟩
    exact (c.and (ih (fun _ e => s _ (below_top e))) (b _ (s _ (at_top _ _)))).congr
      (fun _ _ => p _) (fun _ _ => p _)
  exact h _ nw (fun _ e => e)

end IU13B2.Dyadic.InternalTree.Loom
