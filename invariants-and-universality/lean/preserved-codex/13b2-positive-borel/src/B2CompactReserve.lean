import B2CompactStamp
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


structure lightReserve (V : ZFCModel.{0}) (D e o A : V.obj) : Prop where
  sep : e ≠ o
  region : V.sub D A
  index : ∀ i, V.mem i o → V.atPair D e i
  payload : ∀ x, V.mem x D → V.atPair D o x

theorem lightReserve.rank (v : levels V β W) (h : Inaccessible V β) (s' : V.sub (V.app W β) A) :
    lightReserve V (V.app W β) V.empty V.omega A := by
  have m := rank_omega_mem h v
  have n := v.trans h.1.1 (at_top _ _) _ m
  refine ⟨fun e => ?_,s',fun _ y => ?_,fun _ z => ?_⟩
  · exact not_self (e ▸ V.laws.infinity.1.1 : V.mem V.empty V.empty)
  · exact rank_limit_closed_ordered v h.1.1 (inaccessible_no_last_rank h)
      (n _ V.laws.infinity.1.1) (n _ y)
  exact rank_limit_closed_ordered v h.1.1 (inaccessible_no_last_rank h) m z

theorem lightReserve.stamp
    (a : lightReserve V D e d A) (iw : V.mem i d) (x₀ : V.mem x (V.power A)) :
    ∃ p, V.mem p (V.power A) ∧ lightStamp V D e d i x p := by
  obtain ⟨p,t⟩ := V.cut A (push e (push d (push D (push i (V.env x)))))
    (fun s => s 0 = V.ordered (s 1) (s 4) ∨
      (∃ y, V.mem y (s 5) ∧ V.mem y (s 3) ∧ s 0 = V.ordered (s 2) y) ∨
      (V.mem (s 0) (s 5) ∧ ¬V.mem (s 0) (s 3))) (by int16410)
  change ∀ z, V.mem z p ↔ V.mem z A ∧ (z = V.ordered e i ∨
    (∃ y, V.mem y x ∧ V.mem y D ∧ z = V.ordered d y) ∨ (V.mem z x ∧ ¬V.mem z D)) at t
  refine ⟨p,(V.laws.power_spec _ _).mpr (fun _ w => ((t _).mp w).1),
    (t _).mpr ⟨a.region _ (a.index _ iw),.inl rfl⟩,?_,fun _ w => ((t _).mp w).2⟩
  intro y u
  exact ⟨fun w => (t _).mpr ⟨a.region _ (a.payload _ w),.inr (.inl ⟨_,u,w,rfl⟩)⟩,
    fun w => (t _).mpr ⟨(V.laws.power_spec _ _).mp x₀ _ u,.inr (.inr ⟨u,w⟩)⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
