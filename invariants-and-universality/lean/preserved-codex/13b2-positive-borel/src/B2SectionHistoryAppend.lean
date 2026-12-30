import B2SectionHistoryUnique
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


theorem readChain.append (r : readChain V V.omega B Q D R W n F) (nw : V.mem n V.omega)
    (a : readAt V V.omega B Q D R n X u c)
    (b : ∀ k Y v e, readRow V F k Y v e → ∃ E, V.atPair W k E ∧ readLag V E Y e X c) :
    readChain V V.omega B Q D R W (V.succ n) (readAppend V F n X u c) := by
  refine ⟨?_,?_,?_⟩
  · intro k h
    rcases (V.mem_succ _ _).mp h with z|rfl
    · obtain ⟨Y,v,e,l⟩ := r.1 _ z
      exact ⟨_,_,_,readAppend.iff.mpr (.inl l)⟩
    exact ⟨X,u,c,readAppend.iff.mpr (.inr ⟨rfl,rfl,rfl,rfl⟩)⟩
  · intro k Y v e h
    rcases readAppend.iff.mp h with z|⟨rfl,rfl,rfl,rfl⟩
    · obtain ⟨d,g⟩ := r.2.1 _ _ _ _ z
      exact ⟨(V.mem_succ _ _).mpr (.inl d),g⟩
    exact ⟨(V.mem_succ _ _).mpr (.inr rfl),a⟩
  intro k m A v e Y v' e' q p lt
  rcases readAppend.iff.mp q with z|⟨rfl,rfl,rfl,rfl⟩
  · rcases readAppend.iff.mp p with t|⟨rfl,rfl,rfl,rfl⟩
    · exact r.2.2 _ _ _ _ _ _ _ _ z t lt
    exact b _ _ _ _ z
  rcases readAppend.iff.mp p with t|⟨rfl,rfl,rfl,rfl⟩
  · exact (IU16410.not_self V _ ((ord_mem V.omega_ord nw).1 _ (r.2.1 _ _ _ _ t).1 _ lt)).elim
  exact (IU16410.not_self V _ lt).elim

theorem readChain.empty (V : ZFCModel.{0}) (B Q D R W : V.obj) :
    readChain V V.omega B Q D R W V.empty V.empty ∧ readUnique V V.empty := by
  have no : ∀ k X v c, ¬readRow V V.empty k X v c := fun _ _ _ _ => V.laws.empty_spec _
  exact ⟨⟨fun _ z => (V.laws.empty_spec _ z).elim,fun _ _ _ _ h => (no _ _ _ _ h).elim,
    fun _ _ _ _ _ _ _ _ h => (no _ _ _ _ h).elim⟩,fun _ _ _ _ _ _ _ h => (no _ _ _ _ h).elim⟩

end IU13B2.Dyadic.InternalTree.Loom
