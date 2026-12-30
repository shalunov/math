import B2SectionEdgeIssuer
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


theorem stagePreparation.noInternalDrop
    (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (h : Inaccessible V κ) (v : levels V κ H) (x : V.app L V.empty = V.app H κ)
    (a : Inaccessible V η) (y : V.mem η κ) (b : V.Ordinal β) (q : V.mem η β)
    (r₀ : risingStock V W) (ag : V.sub G₁ A)
    (bound : ∀ n z, V.mem n V.omega → V.mem z G₁ → V.mem z (V.app L n) → rootBound V L J β n z)
    (edges : ∀ k m j, V.mem k V.omega → V.mem m V.omega → chartPred V I k m →
      StageArrow V J k (V.succ m) j → ∃ C B N μ ℓ J' K ξ E,
      internalIssuer V L W G₁ k m j C B N μ ℓ J' K ξ E) : False := by
  have z := V.laws.infinity.1.1
  have bw := b.1 _ q _ a.2.1
  obtain ⟨ν,vn,vb,big,least⟩ := widthGuard.least h v a y
  have rf : rankFloor V κ H ν := ⟨h,v,big,vn,least⟩
  have l : V.mem ν (V.app α V.empty) := by
    apply s₃.collapsed.above b z
    rcases V.ord_compare big.1.1 a.1.1 with i|p
    · rw [V.laws.ext ν η (fun _ => ⟨vb _,i _⟩)]
      exact q
    exact b.1 _ q _ p
  have r := (s₃.full.2 _ z).2.1.includeRank (s₃.collapsed.original.1.2.1 _ z).2 l
    (by rw [x];exact v.mono h.1.1 (at_top _ _) vn) v h.1.1 vn
  obtain ⟨k,m,j,X,Y,u,v₀,c,e,st⟩ := s₃.lastReading r r₀
  obtain ⟨C,B,N,μ,ℓ,J',K,ξ,E,d₁⟩ := edges k m j st.earlier st.index st.pred st.arrow
  obtain ⟨rec₀,bs⟩ := s₃.relativeRecord h v x b bw st.earlier st.index d₁ ag bound st.pred st.arrow
  obtain ⟨C',B',N',μ',ℓ',I',K',η',s₁,i₁,i₂,_,_,_⟩ := s₃.pullRecord st rec₀
    (s₃.segmentClosureAt h v x bw st.earlier) (s₃.segmentClosureAt h v x bw st.index)
  obtain ⟨b₁,A',T',p,i',g₁,sel,sq,d₀⟩ := s₃.localJoin st s₁ h v x b bw
  have clip := st.first.clip (s₃.clipAt h v x b bw st.earlier)
    (s₃.segmentClosureAt h v x bw st.earlier).1
  have sp := s₁.correct sel sq d₀ clip
  apply s₃.relativeImpossible st rfl sp rf x b bw _ _ _ _ _ d₁.oldLevel.1 _ d₁.newLevel.1 _ d₁.support
  · rw [i₂]; exact rec₀.span
  · rw [i₂]; exact rec₀.data.2.2.2.2.2.1
  · rw [i₁]; exact d₁.height
  · rw [i₁]; exact d₁.high
  · rw [i₁]; exact bs
  · rw [i₁]; exact d₁.oldLevel.2
  · rw [i₁]; exact d₁.newLevel.2

end IU13B2.Dyadic.InternalTree.Loom
