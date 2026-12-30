import B2RegularBoundary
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



theorem regularAfter (h : Inaccessible V κ) (v : levels V κ H) (b : V.mem β κ)
    (w : V.mem V.omega β) : ∃ χ, V.mem χ κ ∧ V.mem β χ ∧ V.Cofinality χ χ := by
  obtain ⟨k,χ,i,s',_,d,e⟩ := fixedRegularBoundary (ord_mem h.1.1 b) w
  have m := rank_subset_mem v (v.ordinals h.1.1 (at_top _ _) _ b) s'
  obtain ⟨γ,y,t⟩ := rank_member_small h v (rank_power_mem h v m)
  refine ⟨_,(V.ord_compare d.next.1.1 h.1.1).resolve_left ?_,e,Fragment.regular i d⟩
  intro u
  exact Fragment.diagonal V k (ZFCModel.trans t (d.below _ (u _ y)))

theorem regularTail (h : Inaccessible V κ) (v : levels V κ H) (b : V.mem β κ) :
    ∃ C, V.sub C κ ∧ (∀ x, V.mem x C → V.mem β x ∧ V.Cofinality x x) ∧
      ∀ y, V.mem y κ → ∃ x, V.mem x C ∧ V.mem y x := by
  obtain ⟨C,w⟩ := V.cut κ (V.env β)
    (fun s => V.mem (s 1) (s 0) ∧ V.Cofinality (s 0) (s 0)) (by
      obtain ⟨p,e⟩ := sharpEMUniform.both (sharpEMUniform.atom 1 0) (cofinal_form 0 0)
      exact ⟨p,e V⟩)
  change ∀ x, V.mem x C ↔ V.mem x κ ∧ V.mem β x ∧ V.Cofinality x x at w
  refine ⟨C,fun _ u => ((w _).mp u).1,fun _ u => ((w _).mp u).2,?_⟩
  have up : ∀ i j, V.mem i κ → V.mem j κ → ∃ k, V.mem k κ ∧ V.mem i k ∧ V.mem j k := by
    intro i j a c
    rcases V.ord_compare (ord_mem h.1.1 a) (ord_mem h.1.1 c) with l|l
    · exact ⟨_,inaccessible_succ_mem h a,(V.mem_succ _ _).mpr (.inr rfl),
        (V.mem_succ _ _).mpr ((h.1.1.2.2 _ _ c a).elim Or.inr fun t =>
          .inl (t.resolve_right fun t' => IU16410.not_self V _ (l _ t')))⟩
    exact ⟨_,inaccessible_succ_mem h c,(V.mem_succ _ _).mpr (.inl l),
      (V.mem_succ _ _).mpr (.inr rfl)⟩
  intro y t
  obtain ⟨i,a,r,s'⟩ := up _ _ b t
  obtain ⟨j,c,p,q⟩ := up _ _ a h.2.1
  obtain ⟨x,d,e,u⟩ := regularAfter h v c q
  have tx := h.1.1.2.1 _ d
  exact ⟨_,(w _).mpr ⟨d,tx _ (tx _ e _ p) _ r,u⟩,tx _ (tx _ e _ p) _ s'⟩


end IU13B2.Dyadic.InternalTree.Loom
