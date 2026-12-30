import B2FixedTreeRank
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

theorem fixedTreeRank (h : Inaccessible V κ) (v : levels V κ H)
    (d : V.mem D (V.app H κ))
    (p : ∀ x y, V.atPair Z x y ↔ V.mem x D ∧ V.mem y D ∧ ActualAttemptExtends V x y)
    (o : V.Ordinal θ) (m : V.Map r D θ)
    (u : ∀ x y, V.mem x D → V.mem y D → V.atPair Z x y → V.mem (V.app r x) (V.app r y)) :
    ∃ Z' θ' r', fixedMeasure V (V.app H κ) D Z' θ' r' := by
  obtain ⟨α,f,a,b,c,t⟩ := fixedCompress o m
  have i := fixedHeight h v d a b c
  obtain ⟨z,w,l⟩ := fixedCleanOrder h v d Z
  refine ⟨_,_,_,d,w,i,rank_map_mem h v d i b,a,b,?_,?_⟩
  · intro x s y q
    rw [l.2 _ _ s q,p]
    exact ⟨fun r => r.2.2,fun r => ⟨s,q,r⟩⟩
  intro x s g y q j e
  have xd := (pair_domain b g).1
  have yd := (pair_domain b j).1
  rw [← map_at b g,← map_at b j]
  exact t _ _ xd yd (u _ _ xd yd ((l.2 _ _ xd yd).mp e))

/-- The target is the very first stage. In the negative case the entire
    attempt set, comparison and a genuine ordinal-valued ranking are all
    members of the larger rank containing that stage. -/
theorem chartCopy.fixedDichotomy (c : chartCopy V L I J U F P A T f π R)
    (l : chartEnum V (V.app f L) T E) (q : chartBase V (V.app L V.empty))
    (h : Inaccessible V κ) (v : levels V κ H) (qx : V.mem (V.app L V.empty) (V.app H κ)) :
    OriginalGoodAttemptLimit V (V.app f L) (V.app f I) π (V.app L V.empty) ∨
      ∃ D Z θ r, (∀ x, V.mem x D ↔ ActualAttemptNode V V.omega V.empty
        (V.app f I) E (V.app f J) π (V.app L V.empty) x) ∧ fixedMeasure V (V.app H κ) D Z θ r := by
  obtain ⟨D,Z,t,u,b⟩ := c.attempts l
  rcases b with y|⟨θ,r,o,m,w⟩
  · exact .inl y
  have a := c.placed.hull.c
  have s := (q.small.contains a.transitive a.count).1
  have z := c.placed.tree.orig.ranks _ V.laws.infinity.1.1
  have i := rank_subset_mem v qx (show V.sub D (V.app L V.empty) from
    fun x g => q.small.attempt z q.omega a.count s l ((t _).mp g))
  obtain ⟨Z',θ',r',p⟩ := fixedTreeRank h v i u o m w
  exact .inr ⟨_,_,_,_,t,p⟩

end IU13B2.Dyadic.InternalTree.Loom
