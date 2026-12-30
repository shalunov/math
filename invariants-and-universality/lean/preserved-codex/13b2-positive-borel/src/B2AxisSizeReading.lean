import B2PatternWhole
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


theorem chartCount.imageOnto (m : V.Map f X Y) (o : V.Onto f X Y) (t : Count V X) :
    Count V Y := by
  obtain ⟨G₁,c,a⟩ := chartCount.rangeOfMap m t
  apply chartCount.subset c
  intro y k
  obtain ⟨x,q,rfl⟩ := o _ k
  exact a _ q

theorem signedTrees.letter (p : signedTrees V R γ T U) : ∃ z, V.mem z γ := by
  have h : V.mem V.empty (C V) := (V.laws.power_spec _ _).mpr
    (fun _ m => (V.laws.empty_spec _ m).elim)
  have z := V.laws.infinity.1.1
  by_cases d : V.atPair R V.empty V.empty
  · obtain ⟨f,g,_⟩ := (p.positive _ _ h h).mpr d
    exact ⟨_,(g.2 _ z).1⟩
  obtain ⟨f,g,_⟩ := (p.negative _ _ h h).mpr d
  exact ⟨_,(g.2 _ z).1⟩

theorem actualAlphabet.countBelow (h : V.Ordinal δ) (m : V.sub ξ δ) :
    Count a₀.ext (a₀.emb.j ξ) := by
  have t := chartCount.imageOnto a₀.table.1 a₀.table.onto (a₀.ext.refl_bound _)
  apply chartCount.subset t
  intro x s'
  obtain ⟨y,b,rfl⟩ := (a₀.emb.members _ _).mp s'
  exact (a₀.emb.mem _ _).mpr (a₀.levelsOk.ordinals h (at_top _ _) _ (m _ b))

end IU13B2.Dyadic.InternalTree.Loom
