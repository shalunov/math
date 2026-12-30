import B2WideDescend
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



theorem stageLevel.agrees (p : stageLevel V X ℓ D)
    (t : V.isTrans X) (a : V.sub (V.app W ℓ) X)
    (v : levels V δ W) (k : V.Ordinal δ) (b : V.mem ℓ δ) :
    D = V.app W ℓ := by
  obtain ⟨_,_,Y,y,H,_,rfl,h,e⟩ := p
  have m := v.1.choose_spec
  obtain ⟨B,z⟩ := V.cut (V.succ ℓ) (push W (V.env H))
    (fun s => ∃ x y, V.atPair (s 1) (s 0) x ∧ V.atPair (s 2) (s 0) y ∧ y ≠ x)
    (by sets16410)
  change ∀ i, V.mem i B ↔ V.mem i (V.succ ℓ) ∧
    ∃ x y, V.atPair W i x ∧ V.atPair H i y ∧ y ≠ x at z
  by_contra no
  obtain ⟨i,it,q⟩ := V.laws.foundation B (nonempty_set ((z ℓ).mpr
    ⟨at_top _ _,_,_,(m.2 _ (below_top b)).2,e,no⟩))
  obtain ⟨l,x,u,x₁,u₁,r⟩ := (z _).mp it
  have sub : V.sub i ℓ := by
    rcases (V.mem_succ _ _).mp l with s₁|rfl
    · exact (ord_mem k b).1 _ s₁
    exact fun _ s' => s'
  have j₁ : V.mem i δ := by
    rcases (V.mem_succ _ _).mp l with s₁|rfl
    · exact k.1 _ b _ s₁
    exact b
  have eq : ∀ j, V.mem j i → ∀ y, V.atPair H j y → y = V.app W j := by
    intro j ij y jy
    by_contra bad
    exact q _ ij ((z _).mpr ⟨below_top (sub _ ij),_,_,
      (m.2 _ (below_top (k.1 _ b _ (sub _ ij)))).2,jy,bad⟩)
  rw [← map_at m x₁] at r
  apply r
  apply V.laws.ext
  intro Z
  have su := h.2 _ l _ (pair_domain h.1 u₁).2 u₁ Z
  rw [v.2 i (below_top j₁)]
  constructor
  · intro w
    obtain ⟨j,jb,p,_,d,n⟩ := (su (t _ (t _ y _ (pair_domain h.1 u₁).2) _ w)).mp w
    exact ⟨_,jb,eq j jb _ d ▸ n⟩
  rintro ⟨j,jb,n⟩
  have zx : V.mem Z X := a _ ((v.2 ℓ (below_top b) _).mpr ⟨_,sub _ jb,n⟩)
  have p := h.1.2 _ (below_top (sub _ jb))
  exact (su zx).mpr ⟨_,jb,_,p.1,p.2,(eq _ jb _ p.2).symm ▸ n⟩

end IU13B2.Dyadic.InternalTree.Loom
