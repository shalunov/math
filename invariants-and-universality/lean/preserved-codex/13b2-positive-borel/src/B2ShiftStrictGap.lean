import B2ShiftValueBound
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

/-- A short critical image is strictly below the corresponding long
    image. Thus the two maps used in the copy disagree on their common
    predecessor, despite agreeing throughout the first support. -/
theorem localMove.short_lt_long (a : localMove V δ W H κ ℓ θ R Y j A)
    (ka : V.mem κ A) : V.mem (V.app a.f κ) (V.app j κ) := by
  have h := a.issuer
  have big : Inaccessible V κ := a.issue.inaccessible
  have fo := a.step.map_ordinal a.after ka big.1.1
  have kv := h.v.ordinals h.h.1.1 (at_top _ _) _ h.kδ
  have jo := h.el.map_ordinal h.ty (issuer_below h _ kv) big.1.1
  rcases ord_compare fo jo with sub|lt
  · exfalso
    obtain ⟨i,r⟩ := a.raw
    obtain ⟨U,d⟩ := V.cartesian V.omega ℓ
    obtain ⟨P,p⟩ := V.cartesian a.K κ
    obtain ⟨Z,q⟩ := V.cartesian (V.power U) (V.power P)
    obtain ⟨W',v⟩ := h.v.restrict h.h.1.1 h.kδ
    have width := seedCardinality v big (fun z => (a.edge.tuples z).mp)
    have kl := sub_bound ((ord_mem h.h.1.1 h.ellδ).1 _ h.kell)
    have dp := targetProduct big (V.refl_bound _) p width (V.refl_bound _)
    have du := targetProduct big kl d
      (V.trans (sub_bound (big.1.1.1 _ big.2.1)) kl) (V.refl_bound _)
    have zz := targetProduct big (V.trans kl (into_power V _)) q
      (power_mono du) (power_mono (V.trans dp kl))
    apply targetNoInjection V (V.power ℓ)
    refine V.trans (a.issue.jumpLarge big) (V.trans (sub_bound sub) (V.trans ?_ zz))
    obtain ⟨C,test⟩ := V.relate (V.app a.f κ) Z (push i (V.env j)) (fun v =>
      ∃ s g t x, v 1 = V.ordered s g ∧ V.atPair (v 2) (v 0) x ∧
        V.atPair (v 3) g t ∧ V.atPair t s x ∧ ∀ z, V.atPair t s z → z = x) (by sets16410)
    change V.Rel (V.app a.f κ) Z C (fun y w => ∃ s g t x,
      w = V.ordered s g ∧ V.atPair i y x ∧ V.atPair j g t ∧ V.atPair t s x ∧
      ∀ z, V.atPair t s z → z = x) at test
    have dom := a.after _ (a.step.1.2 _ ka).1
    have pv := column_product h.h h.v (tuplesLow h.v h.h h.kδ
      (fun z => (a.edge.tuples z).mp)) kv p
    have inc := (h.r.trans h.θo (at_top _ _)) _
      (issuer_below h _ (rank_power_mem h.h h.v pv))
    apply disjoint_codes test
    · intro y m
      obtain ⟨s,g,z,l,hit,uniq⟩ := r.code ka d p m
      exact ⟨_,(product_entry q _ _).mpr ⟨z,l⟩,s,g,_,_,rfl,(r.el.1.2 _ (dom _ m)).2,
        (h.el.1.2 _ (inc _ l)).2,hit,uniq⟩
    rintro y y' _ my my' _ ⟨s,g,t,x,rfl,u,k,b,_⟩ ⟨s',g',t',x',eq,u',k',_,unique⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj eq
    rw [←map_at h.el.1 k,map_at h.el.1 k'] at b
    exact r.el.2.1 _ _ (dom _ my) (dom _ my')
      ((map_at r.el.1 u).trans ((unique _ b).trans (map_at r.el.1 u').symm))
  exact lt

end IU13B2.Dyadic.InternalTree.Loom
