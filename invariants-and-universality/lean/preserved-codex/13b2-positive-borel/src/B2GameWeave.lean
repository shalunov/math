import B2GameDistinct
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


theorem doubleClock.gap (d : doubleClock V D)
    (iw : V.mem i V.omega) (jw : V.mem j V.omega) :
    V.app D i ≠ V.succ (V.app D j) := by
  intro h
  obtain rfl := d.distinct iw jw (.inl rfl) (.inr h)
  apply IU16410.not_self V (V.app D i)
  conv => rhs; rw [h]
  exact at_top _ _

theorem doubleClock.weave (d : doubleClock V D) (l : V.Map L V.omega U)
    (r : V.Map R V.omega U) : ∃ F, V.Map F V.omega U ∧
      ∀ i, V.mem i V.omega → V.app F (V.app D i) = V.app L i ∧
        V.app F (V.succ (V.app D i)) = V.app R i := by
  obtain ⟨_,p⟩ := V.relate V.omega U (push D (push L (V.env R)))
    (fun q => ∀ i j, V.atPair (q 2) i j →
      (q 0 = j → V.atPair (q 3) i (q 1)) ∧
      (q 0 = V.succ j → V.atPair (q 4) i (q 1))) (by sets16410)
  obtain ⟨F,m,u⟩ := select p (by
    intro k w
    obtain ⟨n,g,t⟩ := d.cover _ w
    rcases t with rfl|rfl
    · refine ⟨_,(l.2 _ g).1,?_⟩
      intro i j e
      obtain rfl := map_at d.map e
      have h : V.mem i V.omega := by
        obtain ⟨_,a,b⟩ := d.map.1 _ e
        exact (ordered_inj (M:=V) b).1.symm ▸ a
      refine ⟨fun f => ?_,fun f => (d.gap g h f).elim⟩
      obtain rfl := d.distinct g h (.inl rfl) (.inl f)
      exact (l.2 _ g).2
    refine ⟨_,(r.2 _ g).1,?_⟩
    intro i j e
    obtain rfl := map_at d.map e
    have h : V.mem i V.omega := by
        obtain ⟨_,a,b⟩ := d.map.1 _ e
        exact (ordered_inj (M:=V) b).1.symm ▸ a
    refine ⟨fun f => (d.gap h g f.symm).elim,fun f => ?_⟩
    obtain rfl := d.distinct g h (.inr rfl) (.inr f)
    exact (r.2 _ g).2)
  refine ⟨F,m,?_⟩
  intro i w
  have h := d.map.2 i w
  exact ⟨(map_at l ((u _ h.1 _ _ h.2).1 rfl)).symm,
    (map_at r ((u _ (V.laws.infinity.1.2 _ h.1) _ _ h.2).2 rfl)).symm⟩

end IU13B2.Dyadic.InternalTree.Loom
