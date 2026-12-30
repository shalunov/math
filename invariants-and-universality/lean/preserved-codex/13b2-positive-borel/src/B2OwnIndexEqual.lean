import B2OwnIndexSingleton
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


theorem goodMarkedSet.test_pair (h : goodMarkedSet V κ B X J)
    (o : V.Ordinal κ) (l : V.mem i J) (r : V.mem j J)
    (u : V.mem i j) (d : V.mem β i) (φ : Formula) :
    (∀ y, V.mem y X → V.mem y B → sharpClassSat V.mem (fun x => V.mem x X)
      (push y (push i (fun _ => β))) φ) ↔
    (∀ y, V.mem y X → V.mem y B → sharpClassSat V.mem (fun x => V.mem x X)
      (push y (push j (fun _ => β))) φ) := by
  obtain ⟨F,q,w⟩ := h.level
  have xy (x) (a : V.mem x κ) := (sharp_marked_stage_ordinals o q _ w x (ord_mem o a)).mpr a
  have t := xy _ (o.1 _ (h.ordinals _ l) _ d)
  obtain ⟨a,p,v,ia⟩ := markTupleRead (xy _ (h.ordinals _ l)) t
  obtain ⟨b,p',v',ib⟩ := markTupleRead (xy _ (h.ordinals _ r)) t
  obtain ⟨f,m,y⟩ := markTupleOne l (fun g => not_self g)
  obtain ⟨g,m',y'⟩ := markTupleOne r (fun z => not_self (o.2.1 _ (h.ordinals _ r) _ u _ z))
  have pair : tupleAssignment V i (V.succ V.empty) f g a b := by
    intro x e
    rcases ia _ e with ⟨t,w⟩|⟨t,w⟩ <;> rcases ib _ e with ⟨c,d'⟩|⟨c,d'⟩
    · exact .inr ⟨_,at_top _ _,w.trans y.symm,d'.trans y'.symm⟩
    · exact (c t).elim
    · exact (t c).elim
    exact .inl ⟨w.trans d'.symm,w.symm ▸ d⟩
  obtain ⟨G⟩ := sharp_actual_em_decoder V
  obtain ⟨e,k,z⟩ := markQuery.make G φ
  obtain ⟨E,D,I,T,R,W,frame,read⟩ := sharp_actual_em_literal_frame_rows G X B
  have eq : V.atPair T (sharpProgramCode V e k 0) a ↔ V.atPair T (sharpProgramCode V e k 0) b := by
    obtain ⟨s,P,syn,env,eq,_,eq'⟩ := frame
    rw [eq']
    exact h.tails _ l s ⟨⟨P,syn⟩,env⟩ _ (eq ▸ z.code 0) _ (sharp_tag_natural V 1)
      _ _ m m' _ _ p p' pair
  rwa [z.sound read frame p,z.sound read frame p',v,v'] at eq

end IU13B2.Dyadic.InternalTree.Loom
