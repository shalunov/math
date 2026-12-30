import B2OwnWordPad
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


theorem goodMarkedSet.begin (h : goodMarkedSet V κ B X J) (k : V.Ordinal κ)
    (G : SharpEMDecoder V) (q : sharpEMTicketFrame V B X G.C E T)
    (d : V.mem i J) (r : V.mem x i) (nw : V.mem n V.omega)
    (p : markedTuple V J i n z) (t : markedTuple V J i n Z) :
    ∃ a b, jointState V V.omega V.empty X G.C T x x z Z a b := by
  have ord := sharp_marked_stage_ordinals k h.level.choose_spec.1 _ h.level.choose_spec.2
  have all (j) (w : V.mem j κ) := (ord _ (ord_mem k w)).mpr w
  have sub : V.sub J X := fun _ l => all _ (h.ordinals _ l)
  have l := all _ (k.1 _ (h.ordinals _ d) _ r)
  obtain ⟨a,ma,u,v,e⟩ := wordPad l nw (show V.Map _ n X from ⟨p.1.1,fun _ y => ⟨sub _ (p.1.2 _ y).1,(p.1.2 _ y).2⟩⟩)
  obtain ⟨b,mb,u',v',e'⟩ := wordPad l nw (show V.Map _ n X from ⟨t.1.1,fun _ y => ⟨sub _ (t.1.2 _ y).1,(t.1.2 _ y).2⟩⟩)
  have w : tupleAssignment V i n z Z a b := by
    intro j m
    rcases e _ m with c|⟨y,yn,rfl,c⟩
    · rcases e' _ m with f|⟨y,yn,rfl,f⟩
      · exact .inl ⟨c.trans f.symm,c.symm ▸ r⟩
      exact .inr ⟨y,yn,map_at ma (v _ _ (p.1.2 _ yn).2),f⟩
    exact .inr ⟨y,yn,c,map_at mb (v' _ _ (t.1.2 _ yn).2)⟩
  refine ⟨a,b,ma,mb,?_,u,u',fun _ _ _ s l => ⟨_,V.laws.infinity.1.2 _
    (V.omega_ord.1 _ nw _ (pair_domain p.1 s).1),v _ _ s,v' _ _ l⟩⟩
  obtain ⟨s,P,l,m,a',_,c⟩ := q
  intro y u
  rw [c]
  exact h.tails _ d s ⟨⟨P,l⟩,m⟩ _ (a' ▸ u) _ nw _ _ p t _ _ ma mb w

end IU13B2.Dyadic.InternalTree.Loom
