import B2GameClock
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


theorem doubleClock.before (d : doubleClock V D) : ∀ j, V.mem j V.omega →
    ∀ i, V.mem i j → V.mem (V.succ (V.app D i)) (V.app D j) := by
  have a : ∀ j, V.mem j V.omega → ∀ i x y z, V.mem i j → V.atPair D i x →
      V.atPair D j y → z = V.succ x → V.mem z y := by
    refine V.induct (V.env D) (fun q => ∀ i x y z, V.mem i (q 0) → V.atPair (q 1) i x →
      V.atPair (q 1) (q 0) y → z = V.succ x → V.mem z y) (by sets16410) ?_ ?_
    · exact fun _ _ _ _ b => (V.laws.empty_spec _ b).elim
    rintro j h t i x y _ b l m rfl
    change V.atPair D (V.succ j) y at m
    rw [← map_at d.map m,d.step _ h]
    rcases (V.mem_succ _ _).mp b with c|rfl
    · exact below_top (below_top (t _ _ _ _ c l (d.map.2 _ h).2 rfl))
    rw [← map_at d.map l]
    exact at_top _ _
  intro j h i c
  exact a _ h i _ _ _ c (d.map.2 _ (V.omega_ord.1 _ h _ c)).2 (d.map.2 _ h).2 rfl

theorem doubleClock.distinct (d : doubleClock V D)
    (iw : V.mem i V.omega) (jw : V.mem j V.omega)
    (l : k = V.app D i ∨ k = V.succ (V.app D i))
    (r : k = V.app D j ∨ k = V.succ (V.app D j)) : i = j := by
  have no : ∀ m n, V.mem n V.omega → V.mem m n →
      (k = V.app D m ∨ k = V.succ (V.app D m)) →
      (k = V.app D n ∨ k = V.succ (V.app D n)) → False := by
    intro m n w c u v
    have a := d.before _ w _ c
    have z : V.mem k (V.app D n) := by
      rcases u with e|e
      · rw [e]
        exact (ord_mem V.omega_ord (d.map.2 _ w).1).1 _ a _ (at_top _ _)
      rwa [e]
    apply IU16410.not_self V k
    rcases v with b|b
    · exact b.symm ▸ z
    conv => rhs; rw [b]
    exact below_top z
  rcases ord_trichotomy_native (ord_mem V.omega_ord iw) (ord_mem V.omega_ord jw) with h|h|h
  · exact h
  · exact (no _ _ jw h l r).elim
  exact (no _ _ iw h r l).elim

end IU13B2.Dyadic.InternalTree.Loom
