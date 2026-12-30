import B2OwnIndexRegular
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


/-- Insert the predicate test at the designated unused leaf. -/
theorem markGraft (p : V.Product V.omega V.omega P) (h : V.Map e V.omega (V.power P)) :
    ∃ r, V.Map r V.omega (V.power P) ∧
      ∀ t i j, sharpTagAt V r t i j ↔ sharpTagAt V e t i j ∨
        t = sharpTag V 4 ∧ i = sharpTag V 2 ∧ j = V.empty := by
  let a := V.ordered (sharpTag V 2) V.empty
  let z := sharpTag V 4
  have aw : V.mem a P := (p _).mpr ⟨_,_,sharp_tag_natural V 2,sharp_tag_natural V 0,rfl⟩
  have zw : V.mem z V.omega := sharp_tag_natural V 4
  let b₀ := V.adjoin (V.app e z) a
  have b₁ : V.mem b₀ (V.power P) := (V.laws.power_spec _ _).mpr (fun _ w =>
    ((V.adjoin_iff _ _ _).mp w).elim (((V.laws.power_spec _ _).mp (h.2 _ zw).1) _)
      (fun eq => eq.symm ▸ aw))
  obtain ⟨R,r⟩ := V.relate V.omega (V.power P) (push e (push z (V.env b₀))) (fun s =>
    ∃ b, V.atPair (s 2) (s 0) b ∧ ((s 0 = s 3 ∧ s 1 = s 4) ∨
      (s 0 ≠ s 3 ∧ s 1 = b))) (by sets16410)
  change V.Rel V.omega (V.power P) R (fun t y =>
    ∃ b, V.atPair e t b ∧ ((t = z ∧ y = b₀) ∨ (t ≠ z ∧ y = b))) at r
  obtain ⟨q,m,d⟩ := select r (by
    intro t u
    obtain ⟨b,c⟩ := h.2 t u
    by_cases v : t = z
    · exact ⟨_,b₁,_,c,.inl ⟨v,rfl⟩⟩
    exact ⟨_,b,_,c,.inr ⟨v,rfl⟩⟩)
  refine ⟨q,m,?_⟩
  intro t i j
  constructor
  · rintro ⟨b,l,c⟩
    have u := (pair_domain m l).1
    obtain ⟨b',w,x⟩ := d t u
    rw [← map_at m l] at c
    rcases x with ⟨rfl,v⟩|⟨_,v⟩
    · rw [v,show b₀ = V.adjoin b' a by unfold b₀; rw [map_at h w]] at c
      rcases (V.adjoin_iff _ _ _).mp c with t|v
      · exact .inl ⟨_,w,t⟩
      exact .inr ⟨rfl,ordered_inj (M := V) v⟩
    exact .inl ⟨_,w,v ▸ c⟩
  rintro (⟨b,l,c⟩|⟨rfl,rfl,rfl⟩)
  · have u := (pair_domain h l).1
    obtain ⟨b',w,x⟩ := d t u
    obtain rfl := (map_at h l).symm.trans (map_at h w)
    refine ⟨_,(m.2 _ u).2,?_⟩
    rcases x with ⟨t',v⟩|⟨_,v⟩
    · rw [v,show b₀ = V.adjoin b a by unfold b₀; rw [← t',map_at h l]]
      exact (V.adjoin_iff _ _ _).mpr (.inl c)
    rwa [v]
  obtain ⟨b,_,x⟩ := d _ zw
  refine ⟨_,(m.2 _ zw).2,?_⟩
  rw [(x.resolve_right (fun v => v.1 rfl)).2]
  exact (V.adjoin_iff _ _ _).mpr (.inr rfl)

end IU13B2.Dyadic.InternalTree.Loom
