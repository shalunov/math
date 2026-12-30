import B2OrdinarySequence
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


def scaleStep (V : ZFCModel.{0}) (p z x : V.obj) :=
  ∃ a b F, firstRegular V p z a ∧ b = V.succ a ∧
    relativeHistory V (firstRegular V a) b F ∧ V.atPair F b x

theorem scaleStep.definable (p i j : Nat) :
    V.D (fun s => scaleStep V (s p) (s i) (s j)) := by
  apply ZFCModel.D.some
  apply ZFCModel.D.some
  apply ZFCModel.D.some
  apply ZFCModel.D.both
  · apply firstRegular.definable
  apply ZFCModel.D.both
  · sets16410
  apply ZFCModel.D.both
  · apply relative_history_parameter_definable firstRegular.definable
  apply ZFCModel.D.atPair

theorem scaleStep.unique (z x y : V.obj) (a : scaleStep V p z x)
    (b : scaleStep V p z y) : x = y := by
  obtain ⟨i,_,f,d,rfl,h,l⟩ := a
  obtain ⟨j,_,g,e,rfl,q,k⟩ := b
  obtain rfl := firstRegular.unique _ _ _ d e
  have o := ordinal_succ_native d.1.2.2.1.1
  have r := relative_history_coherent o o firstRegular.unique h q _ (at_top _ _) (at_top _ _)
  obtain ⟨_,_,_,m,_⟩ := h
  obtain ⟨_,_,_,n,_⟩ := q
  rwa [map_at m l,map_at n k] at r

theorem scaleStep.existsAbove (o : V.Ordinal p) (w : V.mem V.omega p) (z : V.obj) :
    ∃ x, scaleStep V p z x := by
  obtain ⟨a,r⟩ := firstRegular.existsAbove o w z
  have l := r.1.2.2.1.1
  obtain ⟨F,t⟩ := relative_history_with_parameter a firstRegular.definable firstRegular.unique
    (firstRegular.existsAbove l (l.1 _ r.1.1 _ w)) (ordinal_succ_native l)
  have tt := t
  obtain ⟨_,_,rfl,m,_⟩ := tt
  exact ⟨_,_,_,_,r,rfl,t,(m.2 _ (at_top _ _)).2⟩

theorem scaleStep.properties (o : V.Ordinal z) (s : scaleStep V p z x) :
    V.Cofinality x x ∧ V.mem p x ∧ V.mem z x ∧
      ∃ a g, V.mem z a ∧ V.mem a x ∧ hasRegularScale V a x g := by
  obtain ⟨a,_,F,r,rfl,t,e⟩ := s
  obtain ⟨c,l,g,d⟩ := firstRegular.sequence r.1.2.2.1.1 t e
  exact ⟨c,c.1.1.1 _ l _ r.1.1,c.1.1.1 _ l _ (r.1.2.1 o),_,_,r.1.2.1 o,l,d⟩

end IU13B2.Dyadic.InternalTree.Loom
