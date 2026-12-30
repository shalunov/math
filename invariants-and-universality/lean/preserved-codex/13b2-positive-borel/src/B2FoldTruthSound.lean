import B2FoldTruthCode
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


theorem foldInj.iff (e : V.Map j A B) : foldInj V j ↔ V.InjOn j A := by
  have dom {a b} (r : V.atPair j a b) : V.mem a A := by
    obtain ⟨d,h,w⟩ := e.1 _ r
    exact (ordered_inj (M:=V) w).1.symm ▸ h
  exact ⟨fun z _ _ u w => z _ _ (e.2 _ u).2 _ _ (e.2 _ w).2,
    fun z _ _ r _ _ s t => z _ _ (dom r) (dom s) ((map_at e r).trans (t.trans (map_at e s).symm))⟩

theorem foldTuples.all (r : foldTuples V X n A U)
    (u : V.mem U X) (a : V.mem A X) (t : V.isTrans X)
    (l : innerFinite V X) (p : V.mem n V.omega) : codes V n A U :=
  fun _ => ⟨fun h => (r _ (t _ u _ h)).mp h,
    fun m => (r _ (l _ p _ (fixedMapUp (t _ a) m))).mpr m⟩

theorem foldTruth.sound (r : foldTruth V X V.omega A B j) (c : chartLists V X)
    (a : V.mem A X) (b : V.mem B X) : Elementary V A B j := by
  obtain ⟨m,i,g⟩ := r
  refine ⟨m,(foldInj.iff m).mp i,?_⟩
  intro n p U W s t D E z f h v w e
  obtain ⟨U',u,W',y,H,_,k,l,d,q⟩ := g _ p
  have du := k.all u a c.trans c.internalFinite p
  have dw := l.all y b c.trans c.internalFinite p
  have uu : U' = U := V.laws.ext _ _ fun _ => (du _).trans (s _).symm
  have ww : W' = W := V.laws.ext _ _ fun _ => (dw _).trans (t _).symm
  subst U' W'
  apply q _ _ (z _ (d.read s t)) _ v _ w
  intro x h₁
  have pair := (((s _).mp v).2 _ h₁)
  have entry := (((t _).mp w).2 _ h₁).2
  rw [e _ h₁] at entry
  exact ⟨_,pair.2,_,(m.2 _ pair.1).2,entry⟩

end IU13B2.Dyadic.InternalTree.Loom
