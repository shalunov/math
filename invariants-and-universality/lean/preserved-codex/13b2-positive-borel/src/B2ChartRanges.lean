import B2ChartShift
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


/-- The single first-order closure law needed from the root. -/
def chartRanges (V : ZFCModel.{0}) (X : V.obj) :=
  ∀ u, V.mem u X → ∃ r, V.mem r X ∧ ∀ y, V.mem y X →
    (V.mem y r ↔ ∃ k, V.mem k X ∧ graphIn V X u k y)

theorem chartRanges.form (V : ZFCModel.{0}) :
    Adm V (fun X _ => chartRanges V X) := by
  have g := graphIn_adm V 3 6 5 (by decide) (by decide) (by decide)
  refine (((((Emb.member V 5 4).iff (g.some 6)).all 5).some 4).all 3).congr ?_
  intro X s
  simp (disch := decide) only [chartRanges,Function.update_self,Function.update_of_ne]

theorem chartRanges.down (u : chartRanges V X) (e : Elementary V X Y j)
    (x₁ : V.mem x X) : chartRanges V Y :=
  (e.transfer3 (chartRanges.form V) x₁ x₁ x₁).mp u

theorem chartRanges.rank (h : Inaccessible V κ) (v : levels V κ H) :
    chartRanges V (V.app H κ) := by
  have a := v.trans h.1.1 (at_top _ _)
  intro u ux
  obtain ⟨r,t⟩ := V.cut (V.sUnion (V.sUnion u)) (V.env u)
    (fun s => ∃ k, V.atPair (s 1) k (s 0)) (by sets16410)
  change ∀ y, V.mem y r ↔ V.mem y (V.sUnion (V.sUnion u)) ∧ ∃ k, V.atPair u k y at t
  refine ⟨r,rank_subset_mem v (rank_union_mem h v (rank_union_mem h v ux))
    (fun _ m => ((t _).mp m).1),?_⟩
  intro y yy
  rw [t]
  constructor
  · rintro ⟨_,k,w⟩
    have kx := (sharp_ambient_ordered_mem_fields a (a _ ux _ w)).1
    exact ⟨k,kx,(graphIn_iff a ux kx yy).mpr w⟩
  rintro ⟨k,kx,z⟩
  have w := (graphIn_iff a ux kx yy).mp z
  exact ⟨(V.laws.union_spec _ _).mpr ⟨V.pair k y,(V.laws.union_spec _ _).mpr
    ⟨V.ordered k y,w,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,
    (V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,_,w⟩


end IU13B2.Dyadic.InternalTree.Loom
