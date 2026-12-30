import B2RebaseAccess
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



def secondDescent (V : ZFCModel.{0}) (X Y W ℓ β η μ ν : V.obj) (s : returnData V) :=
  ∀ L I J U F, fixedFrame V L I J U F → V.app L V.empty = X →
    V.app L (V.succ V.empty) = Y → ∀ params : List V.obj,
    ∃ req w, frameRequest V L I J U F (V.app W η) (ℓ :: V.app W ℓ :: (s.values ν ++ params)) req w ∧
      req.target = V.app W η ∧
      (((∃ σ, copyGameBranch V req.attempts req.edges σ) ∧
          OriginalGoodAttemptLimit V req.stages req.order req.root req.target) ∨
        ∃ Z θ r α, fixedMeasure V X req.attempts Z θ r ∧
          (∀ k b, V.mem k V.omega → StageArrow V J V.empty k b →
            V.mem (V.app w k) (V.app b req.attempts) ∧
              V.app α k = V.app (V.app b r) (V.app w k)) ∧
          ∃ P A T f π R D Q i, stagePreparation V L I J U F α β P A T f π R D Q i ∧
             (∀ z ∈ (ℓ :: V.app W ℓ :: (s.values ν ++ params)), V.mem z A) ∧
             ∃ j B p e, pinnedCompression V L f Q D i (V.succ V.empty) W ℓ β j B p e ∧
               (∀ z, V.mem z A → V.mem z (V.app D (V.succ V.empty)) → carried V B e f p z) ∧
               s.newArrow f p (V.app L V.empty) (V.app D V.empty) B (V.app W η) μ ν)

theorem localMove.secondDescent (r : localMove V δ W H κ ℓ θ R Y j (V.app W σ))
    (a : Inaccessible V η) (t : V.mem η ℓ) (b : Inaccessible V β)
    (m : V.mem ℓ β) (u : Inaccessible V σ) (l : V.mem β σ) (z : V.mem σ δ)
    (s' : exactStrength V δ W ℓ r.T) (d : belowCriticalClosed V κ r.T)
    (s : returnData V) (j₁ : s.base (V.app W η) μ ν) (n₀ : V.mem ν β)
    (k₁ : V.mem μ η) (q₀ : ∀ z ∈ s.values ν, V.mem z r.T) :
    secondDescent V (V.app W σ) r.T W ℓ β η μ ν s := by
  intro L I J U F fr x y params
  have o := r.issuer.h.1.1
  have w := r.issuer.v
  have k := u.1.1.1 _ l _ m
  have k' := u.1.1.1 _ k _ t
  obtain ⟨H',v⟩ := w.restrict o z
  have h := x.trans (w.agree v o (below_top z) (at_top _ _))
  obtain ⟨req,W',p,q,f₀⟩ := fr.preparedGame u v h a k' l b.2.1 (ℓ :: V.app W ℓ :: (s.values ν ++ params))
  rw [← w.agree v o (below_top z) (below_top k')] at p q
  refine ⟨_,_,p,q,?_⟩
  rcases f₀ with win|⟨Z,θ,r₀,α,me,atN,P,A,T,f,π,R,D,Q,i,c,ca⟩
  · exact .inl win
  rw [x] at me
  have g₀ : V.sub (V.app W ℓ) (V.app L V.empty) := by
    rw [x]
    exact w.mono o (below_top z) k
  obtain ⟨j₀,Y₀,g,e,first,r₁⟩ := c.carryPinned u v h b (V.laws.infinity.1.2 _ V.laws.infinity.1.1) r.issuer.ωκ
    (by rw [y]; exact d) w o (o.1 _ z _ l) m g₀ (by rw [y]; exact s'.2.2.1)
    (ca _ (by simp)) (ca _ (by simp))
  have b₁ : ∀ z ∈ s.values ν, V.mem z A := fun _ k => ca _ (by simp [k])
  have u₁ : ∀ z ∈ s.values ν, V.mem z (V.app L (V.succ V.empty)) := by rw [y]; exact q₀
  have v₁ := c.rebaseAt u v h b w o (o.1 _ z _ l) a t m k₁
    (V.laws.infinity.1.2 _ V.laws.infinity.1.1) j₁ n₀ u₁ b₁ first r₁
  exact .inr ⟨_,_,_,_,me,atN,_,_,_,_,_,_,_,_,_,c,ca,_,_,_,_,first,r₁,v₁⟩

end IU13B2.Dyadic.InternalTree.Loom
