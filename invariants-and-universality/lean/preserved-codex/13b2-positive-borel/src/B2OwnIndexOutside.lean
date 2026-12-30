import B2OwnGroundMain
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


theorem goodMarkedSet.cofinal_mark (h : goodMarkedSet V κ B X J)
    (k : V.Card κ) (u : V.mem V.omega κ) (s : V.sub B κ)
    (l : ∀ a, V.mem a κ → ∃ b, V.mem b B ∧ ¬V.mem b a) :
    ¬∃ z, V.mem z X ∧ ∀ y, V.mem y X → V.mem y B → V.mem y z := by
  rintro ⟨z,v,a⟩
  have lim : ¬∃ b, V.mem b κ ∧ κ = V.succ b := by
    rintro ⟨b,_,rfl⟩
    apply rowCard.notSucc _ k
    rcases (V.mem_succ _ _).mp u with e|e
    · exact k.1.2.1 _ (at_top _ _) _ e
    rw [← e]
    exact fun _ r => r
  obtain ⟨F,f,q⟩ := h.level
  have top := sharp_marked_stage_ordinals k.1 f _ q
  obtain ⟨b,Y,w,p,t⟩ := ((f.choose_spec.choose_spec.2.2 _ _ q).2 lim _).mp v
  have o := ord_mem k.1 w
  obtain ⟨y,m,n⟩ := l _ w
  have r := ord_mem k.1 (s _ m)
  have member := a _ ((top _ r).mpr (s _ m)) m
  have sub : relativeLast V (sharpMarkedDefBase V B) b Y := by
    obtain ⟨Y',G,g,r⟩ := sharp_marked_stage_exists V B b o
    have co := relative_history_coherent k.1 o (fun z x y zx zy => by
      obtain ⟨_,_,u⟩ := sharp_marked_def_base_exists_unique V B z
      exact (u x zx).trans (u y zy).symm) f g _ (below_top w) (at_top _ _)
    rw [map_at f.choose_spec.choose_spec.2.1 p,map_at g.choose_spec.choose_spec.2.1 r] at co
    exact co.symm ▸ (show relativeLast V (sharpMarkedDefBase V B) b Y' from ⟨G,g,r⟩)
  obtain ⟨G,g,x⟩ := sub
  exact n ((sharp_marked_stage_ordinals o g _ x _ r).mp
    (sharp_marked_stage_transitive o ⟨G,g,x⟩ _ t _ member))

end IU13B2.Dyadic.InternalTree.Loom
