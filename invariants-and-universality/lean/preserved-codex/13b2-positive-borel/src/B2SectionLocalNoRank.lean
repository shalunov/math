import B2SectionLocalOld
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


theorem stagePreparation.noRank
    (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (h : Inaccessible V κ) (v : levels V κ H) (x : V.app L V.empty = V.app H κ)
    (b : Inaccessible V β) (bw : V.mem V.omega β)
    (r₀ : risingStock V W)
    (edges : ∀ k m j, V.mem k V.omega → V.mem m V.omega → chartPred V I k m →
      StageArrow V J k (V.succ m) j → ∃ C B N μ ℓ J' K η E,
      oldRestriction V A W (V.app D k) (V.app D m) (V.app L k) (V.app L (V.succ m)) j
        k m C B N μ ℓ J' K η ∧
      Inaccessible V ℓ ∧ V.mem ℓ (V.app α (V.succ m)) ∧
      V.mem E (V.app L m) ∧ stageLevel V (V.app L m) ℓ E ∧
      V.mem E (V.app L (V.succ m)) ∧ stageLevel V (V.app L (V.succ m)) ℓ E ∧
      V.atPair W m E) : False := by
  have z := V.laws.infinity.1.1
  have y := s₃.collapsed.rootHeight
  have bk := stageLevel.root h v b.1.1 (by rw [← x]; exact y.1)
  obtain ⟨ν,vn,vb,big,least⟩ := widthGuard.least h v b bk
  have rf : rankFloor V κ H ν := ⟨h,v,big,vn,least⟩
  have l : V.mem ν (V.app α V.empty) := by
    rcases V.ord_compare big.1.1 b.1.1 with i|q
    · rw [V.laws.ext ν β (fun _ => ⟨vb _,i _⟩)]
      exact y.2
    exact (s₃.collapsed.original.1.2.1 _ z).2.1 _ y.2 _ q
  have a := (s₃.full.2 _ z).2.1.includeRank (s₃.collapsed.original.1.2.1 _ z).2 l
    (by rw [x];exact v.mono h.1.1 (at_top _ _) vn) v h.1.1 vn
  obtain ⟨k,m,j,X,Y,u,v₀,c,e,st⟩ := s₃.lastReading a r₀
  obtain ⟨_,_,_,_,_,_,_,_,_,d,w,o,p,l,q,t,m₁⟩ := edges k m j st.earlier st.index st.pred st.arrow
  exact s₃.excludeOldRestriction st d rf x b.1.1 bw w o p l q t m₁

end IU13B2.Dyadic.InternalTree.Loom
