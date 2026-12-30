import B2ChartBound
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


def chartRoster (V : ZFCModel.{0}) (L I J f E π R W : V.obj) :=
  (∃ B, V.Map W V.omega B) ∧ ∀ k, V.mem k V.omega →
    chartRecord V V.omega V.empty I J L (V.app f I) (V.app f J) E π R k (V.app W k)

theorem chartCopy.roster (c : chartCopy V L I J U F P A T f π R)
    (e : chartEnum V (V.app f L) T E) : ∃ W, chartRoster V L I J f E π R W := by
  have d := c.placed.tree
  obtain ⟨B,b⟩ := chartRecord.bound (I := I) (J := J) (I' := V.app f I) (J' := V.app f J)
    (π := π) (R := R) e d.levels
  obtain ⟨D,h⟩ := V.relate V.omega B
    (push V.omega (push V.empty (push I (push J (push L (push (V.app f I)
      (push (V.app f J) (push E (push π (V.env R))))))))))
    (fun s => chartRecord V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10)
      (s 11) (s 0) (s 1))
    (by
      unfold chartRecord chartPath TreeStep ActualAttemptNode StageArrow SeedPullFunc
        NodeCanonicalRow AttemptCanonicalRead AttemptPrefixDomain AttemptAtomic LevyGraph
      sets16410)
  change V.Rel V.omega B D
    (chartRecord V V.omega V.empty I J L (V.app f I) (V.app f J) E π R) at h
  obtain ⟨W,m,r⟩ := select h (by
    intro k z
    obtain ⟨n,p,path⟩ := d.ancestors k z
    obtain ⟨j,s⟩ := d.orig.arrow _ _ V.laws.infinity.1.1 z (d.root _ z)
    obtain ⟨ρ,g,_,pull,node,read⟩ := c.trace e z path s
    have q : chartRecord V V.omega V.empty I J L (V.app f I) (V.app f J) E π R k
        (V.ordered n (V.ordered p g)) :=
      ⟨n,p,g,_,j,ρ,_,_,rfl,rfl,path,s,pull,(d.levels.2 _ z).2,
        (c.run.domain.choose_spec.2 _ z).2,node,read⟩
    exact ⟨_,b _ _ z q,q⟩)
  exact ⟨W,⟨B,m⟩,r⟩


end IU13B2.Dyadic.InternalTree.Loom
