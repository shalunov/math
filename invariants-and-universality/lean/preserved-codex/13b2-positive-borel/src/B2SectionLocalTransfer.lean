import B2SectionLocalCount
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


variable {C C' B' N' J' K' η' μ' ω' Z₃ W₀ : V.obj}
variable (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
variable (st : readingStop V W₀ Q D R W I J k m j X Y u v₀ c e)
variable (n₀ : n = V.succ m)
variable (sp : localSpan V X Y (V.app D m) (V.app j (V.app D k)) c e j C B N μ ℓ J' K η b A' T' p i' F')

include s₃ st sp in
theorem stagePreparation.localTransfer
    (h : Inaccessible V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (o : V.Ordinal β) (bw : V.mem V.omega β) (ol : V.Ordinal ℓ) :
    V.mem ℓ T' ∧ smallTransfer V T' ℓ Y := by
  have t := sp.span
  have r := sp.record
  have a := r.core
  have v₀' := st.first.limitAt (s₃.limitAt h v x o bw st.earlier)
    (s₃.segmentClosureAt h v x bw st.earlier).1 _ r.cap r.height r.guard
  obtain ⟨u',u₀,mu⟩ := v₀' _ r.bound
  obtain ⟨y,y₀,uy⟩ := v₀' _ u₀
  have tx := st.first.graph.target
  have sq := r.rank.square r.height tx r.cap mu uy y₀
  have s := (t.forward.read (stageSquare.ticket V 0 1)
    (push μ (V.env C)) (by rintro (_|n); exact tx _ r.cut _ a.critical; exact r.cut)).mp sq
  change stageSquare V T' (V.app i' μ) (V.app i' C) at s
  rw [sp.before _ a.critical,sp.image] at s
  have l := (sp.after _ a.width).1
  have c₁ := st.second
  have q : stageSquare V T' ℓ Y := fun _ m g => c₁.graph.target _ r.output _ (s _ m (g.enlarge a.jump))
  have h₀ := s₃.collapsed.copy.placed.tree.diagram
  have h₁ := V.laws.infinity.1.2 _ st.index
  have a₀' := innerEmbedding.ofFull (h₀.admissible _ _ _ st.earlier h₁ (.inr st.pred.1) st.arrow)
    (h₀.ranks _ st.earlier) (h₀.ranks _ h₁)
  have enc := (a₀'.read (stageEncoder.bounded V 0) (V.env (V.app D k))
    (fun _ => (s₃.full.2 _ st.earlier).1)).mp (s₃.encoder h v x bw st.earlier)
  have enc₀ := (t.returnMap.read (stageEncoder.ticket V) (V.env ℓ) (fun _ => l)).mpr enc
  have dec := (stageDecoder.shift c₁.lift c₁.graph.target c₁.full c₁.graph.inside.1).mpr
    (s₃.decoder h v x bw st.index)
  exact ⟨l,q.small ol l r.target enc₀ dec⟩

end IU13B2.Dyadic.InternalTree.Loom
