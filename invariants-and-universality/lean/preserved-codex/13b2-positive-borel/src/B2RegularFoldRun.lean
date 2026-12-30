import B2RegularFoldSetup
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


def nestedDescent (V : ZFCModel.{0}) (X Y W ℓ β η μ ν T' i' R₀ C : V.obj) (s : returnData V) :=
  ∀ L I J U F, fixedFrame V L I J U F → V.app L V.empty = X →
    V.app L (V.succ V.empty) = Y →
    V.app L (V.succ (V.succ V.empty)) = T' → StageArrow V J V.empty (V.succ (V.succ V.empty)) i' →
    ∀ params : List V.obj,
    ∃ req w, frameRequest V L I J U F (V.app W η) (ℓ :: V.app W ℓ :: (s.values ν ++ (R₀ :: C :: params))) req w ∧
      req.target = V.app W η ∧
      (((∃ σ, copyGameBranch V req.attempts req.edges σ) ∧
          OriginalGoodAttemptLimit V req.stages req.order req.root req.target) ∨
        ∃ Z θ r α, fixedMeasure V X req.attempts Z θ r ∧
          (∀ k b, V.mem k V.omega → StageArrow V J V.empty k b →
            V.mem (V.app w k) (V.app b req.attempts) ∧
              V.app α k = V.app (V.app b r) (V.app w k)) ∧
          ∃ P A T f π R D Q i, stagePreparation V L I J U F α β P A T f π R D Q i ∧
             (∀ z ∈ (ℓ :: V.app W ℓ :: (s.values ν ++ (R₀ :: C :: params))), V.mem z A) ∧
             ∃ j B p e, pinnedCompression V L f Q D i (V.succ V.empty) W ℓ β j B p e ∧
               (∀ z, V.mem z A → V.mem z (V.app D (V.succ V.empty)) → carried V B e f p z) ∧
               s.newArrow f p (V.app L V.empty) (V.app D V.empty) B (V.app W η) μ ν ∧
               s.dropped (V.app L V.empty) T' i' (V.app W η) μ ν f p (V.app D V.empty) B
                 (V.app Q (V.succ (V.succ V.empty))) (V.app R (V.succ (V.succ V.empty)))
                 (V.app D (V.succ (V.succ V.empty))) ∧
               s.nested (V.app L V.empty) T' i' (V.app W η) μ ν f p (V.app D V.empty) B
                 (V.app Q (V.succ (V.succ V.empty))) (V.app R (V.succ (V.succ V.empty)))
                 (V.app D (V.succ (V.succ V.empty))) C ∧
               ∃ Y' v c, V.mem Y' B ∧ retainedChart V (V.app Q (V.succ (V.succ V.empty))) Y'
                 (V.app D (V.succ (V.succ V.empty))) v (V.app R (V.succ (V.succ V.empty)))
                 c (V.app f ν) p (V.app f C) (lowered V f p C) ∧
                 V.app v (V.app f C) = lowered V f p C ∧ V.app c (lowered V f p C) = C ∧
                 V.app c (lowered V f p ν) = ν)

variable {p' R₀ C : V.obj}
theorem localMove.nestedDescent (r : localMove V δ W H κ ℓ θ R Y j (V.app W σ))
    (a : Inaccessible V η) (t : V.mem η ℓ) (b : Inaccessible V β)
    (m : V.mem ℓ β) (u : Inaccessible V σ) (l : V.mem β σ) (z : V.mem σ δ)
    (s : returnData V) (j₁ : s.base (V.app W η) μ ν) (n₀ : V.mem ν β)
    (km : V.mem μ η) (hw : Inaccessible V ν)
    (s₂ : s.edge (V.app W σ) (V.app W η) μ ν T' i' W' p')
    (ct : V.mem C T') (hc : stageLevel V T' ν C)
    (run : IU13B2.Dyadic.InternalTree.Loom.matchedDescent V (V.app W σ) r.T W ℓ β η μ ν T' i' R₀ C s) :
    IU13B2.Dyadic.InternalTree.Loom.nestedDescent V (V.app W σ) r.T W ℓ β η μ ν T' i' R₀ C s := by
  intro L I J U F fr x y x₂ ar params
  obtain ⟨req,w₁,rq,rt,r₀⟩ := run _ _ _ _ _ fr x y x₂ ar params
  refine ⟨_,_,rq,rt,?_⟩
  rcases r₀ with win|⟨Z,θ,r₂,α,me,atN,P,A,T,f,π,R,D,Q,i,c,ca,j₀,B,g,e,first,r₁,now,cnt,past⟩
  · exact .inl win
  refine .inr ⟨_,_,_,_,me,atN,_,_,_,_,_,_,_,_,_,c,ca,_,_,_,_,first,r₁,now,cnt,?_,past⟩
  have o := r.issuer.h.1.1
  have w := r.issuer.v
  obtain ⟨H',v⟩ := w.restrict o z
  have h := x.trans (w.agree v o (below_top z) (at_top _ _))
  have one := V.laws.infinity.1.2 _ V.laws.infinity.1.1
  have two := V.laws.infinity.1.2 _ one
  rw [← x₂] at s₂ cnt ct hc
  rw [← x] at s₂
  obtain ⟨_,_,_,_,prev,_⟩ := past
  have lt := (fr.root _ two).resolve_left (by
    intro hx
    have z₁ := at_top V (V.succ V.empty)
    rw [← hx] at z₁
    exact V.laws.empty_spec _ z₁)
  rw [← x₂]
  exact c.nest u v h b w o z l a t m two j₁ n₀ hw (fun _ z₀ => ca _ (by simp [z₀])) km s₂
    lt ar (ca _ (by simp)) ct hc prev cnt

end IU13B2.Dyadic.InternalTree.Loom
