import B2ShiftPlanRegion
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


structure markedWords (V : ZFCModel.{0}) (L I J X R d : V.obj) : Prop where
  lengths : V.Map d V.omega V.omega
  word : ∀ n, V.mem n V.omega → V.mem n X → V.mem (V.app R n) (V.app L n) ∧ V.atPair R n (V.app R n)
  exactRow : ∀ n y, V.mem n V.omega → V.mem n X → V.atPair R n y → V.app R n = y
  grows : ∀ k m j, V.mem k V.omega → V.mem m V.omega → chartPred V I k m →
    StageArrow V J k (V.succ m) j → V.mem k X →
      V.mem (V.app d k) (V.app d (V.succ m)) ∧ V.sub (V.app j (V.app R k)) (V.app R (V.succ m))

variable {J₁ d₁ d₂ U₁ F₁ F₂ O₁ : V.obj}

variable (s₄ : runProgram V L I J U F P T E z G₁ K F₁ A f X D)

include s₄ in
theorem runProgram.join (t : markedWords V L I J X R d) :
    ∃ W, V.Map W V.omega (V.sUnion U) ∧
      (∀ n, V.mem n V.omega → V.mem n X → V.app W n = V.app R n) ∧
      ∀ n b, V.mem n V.omega → ¬V.mem n X → StageArrow V J V.empty n b →
        V.app W n = V.app (V.app b F₁) (V.app D n) := by
  obtain ⟨_,m⟩ := s₄.positions
  have v := s₄.frame
  have up {n y} (w : V.mem n V.omega) (a : V.mem y (V.app L n)) :=
    (V.laws.union_spec _ _).mpr ⟨_,(v.levels.2 _ w).1,a⟩
  obtain ⟨Y,u⟩ := V.relate V.omega (V.sUnion U)
    (push X (push R (push D (push J (push F₁ (V.env V.empty))))))
    (fun s => (V.mem (s 0) (s 2) ∧ V.atPair (s 3) (s 0) (s 1)) ∨
      (¬V.mem (s 0) (s 2) ∧ ∃ b f x, StageArrow V (s 5) (s 7) (s 0) b ∧
        V.atPair b (s 6) f ∧ V.atPair (s 4) (s 0) x ∧ V.atPair f x (s 1))) (by unfold StageArrow; sets16410)
  change V.Rel V.omega (V.sUnion U) Y (fun n y => (V.mem n X ∧ V.atPair R n y) ∨
    (¬V.mem n X ∧ ∃ b f x, StageArrow V J V.empty n b ∧ V.atPair b F₁ f ∧
      V.atPair D n x ∧ V.atPair f x y)) at u
  have e {n b} (w : V.mem n V.omega) (a : StageArrow V J V.empty n b) :=
    v.diagram.admissible _ _ _ V.laws.infinity.1.1 w (v.root _ w) a
  obtain ⟨W,l,q⟩ := select u (by
    intro n w
    by_cases f₀ : V.mem n X
    · obtain ⟨h,b⟩ := t.word _ w f₀
      exact ⟨_,up w h,.inl ⟨f₀,b⟩⟩
    obtain ⟨b,a⟩ := v.diagram.arrow _ _ V.laws.infinity.1.1 w (v.root _ w)
    have h := s₄.shifted w a
    have r₁ := h.plan.ranks.2 _ (s₄.inside w f₀ a)
    exact ⟨_,up w (v.diagram.ranks _ w _ h.bound _ r₁.1),
      .inr ⟨f₀,_,_,_,a,((e w a).1.2 _ s₄.base.ranks).2,(m.2 _ w).2,r₁.2⟩⟩)
  refine ⟨W,l,?_,?_⟩
  · intro n w g
    exact (t.exactRow _ _ w g ((q _ w).resolve_right (fun c => c.1 g)).2).symm
  intro n b w g a
  obtain ⟨_,b',f',x,a',p,j,k⟩ := (q _ w).resolve_left (fun c => g c.1)
  obtain rfl := v.diagram.unique _ _ _ _ a a'
  rw [← map_at (e w a).1 p,← map_at m j] at k
  exact (map_at (s₄.shifted w a).plan.ranks k).symm

end IU13B2.Dyadic.InternalTree.Loom
