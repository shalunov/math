import B2PaddedClock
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


theorem roundClock.cover (p : roundClock V T Z J) :
    ∀ k, V.mem k V.omega → ∃ i, V.mem i V.omega ∧ (k = V.app Z i ∨ k = V.app J i) := by
  have e : ∀ k, V.mem k V.omega → ∃ i, V.mem i V.omega ∧ (V.atPair Z i k ∨ V.atPair J i k) := by
    refine V.induct (push V.omega (push Z (V.env J)))
      (fun q => ∃ i, V.mem i (q 1) ∧ (V.atPair (q 2) i (q 0) ∨ V.atPair (q 3) i (q 0)))
      (by sets16410) ?_ ?_
    · have u := (p.base.2 _ V.laws.infinity.1.1).2
      rw [p.start] at u
      exact ⟨_,V.laws.infinity.1.1,.inl u⟩
    rintro k _ ⟨i,w,s⟩
    change V.mem i V.omega at w
    change V.atPair Z i k ∨ V.atPair J i k at s
    have r (e : V.app J i = k) : V.atPair Z (V.succ i) (V.succ k) := by
      have u := (p.base.2 _ (V.laws.infinity.1.2 _ w)).2
      rwa [p.back _ w,e] at u
    rcases s with a|b
    · by_cases h : V.mem i T
      · have u := (p.mark.2 _ w).2
        rw [p.issue _ w h,map_at p.base a] at u
        exact ⟨_,w,.inr u⟩
      exact ⟨_,V.laws.infinity.1.2 _ w,.inl (r ((p.pad _ w h).trans (map_at p.base a)))⟩
    exact ⟨_,V.laws.infinity.1.2 _ w,.inl (r (map_at p.mark b))⟩
  intro k w
  obtain ⟨i,h,r⟩ := e _ w
  exact ⟨_,h,r.imp (fun l => (map_at p.base l).symm) (fun l => (map_at p.mark l).symm)⟩

theorem roundClock.after (p : roundClock V T Z J) (w : V.mem i V.omega) :
    V.app Z i = V.app J i ∨ V.mem (V.app Z i) (V.app J i) := by
  by_cases h : V.mem i T
  · rw [p.issue _ w h]
    exact .inr (at_top _ _)
  exact .inl (p.pad _ w h).symm

theorem roundClock.before (p : roundClock V T Z J) : ∀ i, V.mem i V.omega →
    ∀ j, V.mem j i → V.mem (V.app J j) (V.app Z i) := by
  have e : ∀ i, V.mem i V.omega → ∀ j a b, V.mem j i → V.atPair J j a →
      V.atPair Z i b → V.mem a b := by
    refine V.induct (push J (V.env Z)) (fun q => ∀ j a b, V.mem j (q 0) →
      V.atPair (q 1) j a → V.atPair (q 2) (q 0) b → V.mem a b) (by sets16410) ?_ ?_
    · exact fun _ _ _ w => (V.laws.empty_spec _ w).elim
    intro i w u j a b c f t
    change V.atPair Z (V.succ i) b at t
    rw [← map_at p.base t,p.back _ w]
    rcases (V.mem_succ _ _).mp c with l|rfl
    · have g : V.mem a (V.app Z i) := u _ _ _ l f (p.base.2 _ w).2
      apply below_top
      rcases p.after w with h|h
      · rwa [← h]
      exact (ord_mem V.omega_ord (p.mark.2 _ w).1).1 _ h _ g
    rw [← map_at p.mark f]
    exact at_top _ _
  intro i w j l
  exact e _ w _ _ _ l (p.mark.2 _ (V.omega_ord.1 _ w _ l)).2 (p.base.2 _ w).2

end IU13B2.Dyadic.InternalTree.Loom
