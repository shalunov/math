import B2OwnWordFold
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


theorem wordPad (a : V.mem x X) (w : V.mem n V.omega) (m : V.Map z n X) :
    ∃ c, V.Map c V.omega X ∧ V.atPair c V.empty x ∧
      (∀ t i, V.atPair z t i → V.atPair c (V.succ t) i) ∧
      ∀ k, V.mem k V.omega → V.app c k = x ∨
        ∃ t, V.mem t n ∧ k = V.succ t ∧ V.app c k = V.app z t := by
  obtain ⟨R,p⟩ := V.relate V.omega X (push n (push z (V.env x)))
    (fun s => (V.mem (s 0) (s 2) ∧ V.atPair (s 3) (s 0) (s 1)) ∨
      (¬V.mem (s 0) (s 2) ∧ s 1 = s 4)) (by sets16410)
  change V.Rel V.omega X R (fun t y => (V.mem t n ∧ V.atPair z t y) ∨ (¬V.mem t n ∧ y = x)) at p
  obtain ⟨b,l,r⟩ := select p (by
    intro t _
    by_cases d : V.mem t n
    · exact ⟨_,(m.2 _ d).1,.inl ⟨d,(m.2 _ d).2⟩⟩
    exact ⟨_,a,.inr ⟨d,rfl⟩⟩)
  obtain ⟨c,k,h⟩ := sharp_assignment_push_exists a l
  have up (t i) (v : V.atPair z t i) : V.atPair c (V.succ t) i := by
    have tm := (pair_domain m v).1
    have t' := V.omega_ord.1 _ w _ tm
    have d := ((r _ t').resolve_right (fun g => g.1 tm)).2
    rw [← map_at m v,map_at m d]
    exact h.2 _ _ _ t' rfl (l.2 _ t').2
  refine ⟨_,k,h.1,up,?_⟩
  intro j e
  rcases omega_split e with rfl|⟨t,u,rfl⟩
  · exact .inl (map_at k h.1)
  rw [map_at k (h.2 _ _ _ u rfl (l.2 _ u).2)]
  rcases r _ u with ⟨d,v⟩|⟨_,v⟩
  · exact .inr ⟨t,d,rfl,(map_at m v).symm⟩
  exact .inl v

end IU13B2.Dyadic.InternalTree.Loom
