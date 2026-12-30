import B2ChartAllArrows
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


/-- The root used around Neeman Claims 5.19–5.20 only needs a large
    regular rank. No inaccessible hypothesis on this rank is required. -/
theorem chartSmall.regular (w : V.mem V.omega θ) (h : V.Cofinality θ θ)
    (v : levels V θ H) : chartSmall V (V.app H θ) := by
  have o := h.1.1
  intro b c s
  apply (v.2 θ (at_top _ _) b).mpr
  by_cases u : ∃ x, V.mem x b
  · obtain ⟨D,d⟩ := V.relate b θ (V.env H)
      (fun s => ∃ X, V.atPair (s 2) (s 1) X ∧ V.sub (s 0) X) (by sets16410)
    change V.Rel b θ D (fun x i => ∃ X, V.atPair H i X ∧ V.sub x X) at d
    have hm := v.1.choose_spec
    obtain ⟨f,m,t⟩ := select d (by
      intro x z
      obtain ⟨i,r,l⟩ := (v.2 θ (at_top _ _) x).mp (s x z)
      exact ⟨i,r,_,(hm.2 _ (below_top r)).2,l⟩)
    obtain ⟨p,k,a⟩ := V.onto_of_small c u
    obtain ⟨g,j,l⟩ := actual_seed_pull_function k m
    have bound : ∃ y, V.mem y θ ∧ ∀ i, V.mem i V.omega → V.mem (V.app g i) y := by
      by_contra no
      apply h.2.2 V.omega w
      refine ⟨g,j,?_⟩
      intro x r
      by_contra notHit
      apply no
      refine ⟨x,r,?_⟩
      intro i iw
      rcases o.2.2 _ _ r (j.2 _ iw).1 with e|e|e
      · exact (notHit ⟨i,iw,.inl e⟩).elim
      · exact (notHit ⟨i,iw,.inr e⟩).elim
      exact e
    obtain ⟨y,r,n⟩ := bound
    refine ⟨y,r,?_⟩
    intro x z
    obtain ⟨i,iw,rfl⟩ := a _ z
    obtain ⟨X,p₁,xs⟩ := t _ z
    rw [← map_at hm p₁] at xs
    have iy := n _ iw
    rw [seed_pull_function_read k m j l iw] at iy
    exact (v.2 y (below_top r) _).mpr ⟨_,iy,xs⟩
  exact ⟨_,w,fun _ z => (u ⟨_,z⟩).elim⟩

theorem chartRankUnion (o : V.Ordinal θ) (v : levels V θ H)
    (a : V.mem x (V.app H θ)) : V.mem (V.sUnion x) (V.app H θ) := by
  obtain ⟨i,z,s⟩ := (v.2 θ (at_top _ _) x).mp a
  refine (v.2 θ (at_top _ _) _).mpr ⟨i,z,?_⟩
  intro y w
  obtain ⟨u,t,l⟩ := (V.laws.union_spec _ _).mp w
  exact v.trans o (below_top z) _ (s _ t) _ l

theorem chartBase.regular (w : V.mem V.omega θ) (h : V.Cofinality θ θ)
    (v : levels V θ H) : chartBase V (V.app H θ) := by
  have o := h.1.1
  have l := chartSmall.regular w h v
  have a := v.trans o (at_top _ _)
  refine ⟨v.ordinals o (at_top _ _) _ w,l,?_,?_⟩
  · intro x p y q
    exact ⟨V.adjoin x y,chartRankUnion o v (l.pair p (l.pair q q)),fun _ _ => V.adjoin_iff _ _ _⟩
  intro u ux
  obtain ⟨r,t⟩ := V.cut (V.sUnion (V.sUnion u)) (V.env u)
    (fun s => ∃ k, V.atPair (s 1) k (s 0)) (by sets16410)
  change ∀ y, V.mem y r ↔ V.mem y (V.sUnion (V.sUnion u)) ∧ ∃ k, V.atPair u k y at t
  refine ⟨r,rank_subset_mem v (chartRankUnion o v (chartRankUnion o v ux))
    (fun _ m => ((t _).mp m).1),?_⟩
  intro y yy
  rw [t]
  constructor
  · rintro ⟨_,k,p⟩
    have kx := (sharp_ambient_ordered_mem_fields a (a _ ux _ p)).1
    exact ⟨k,kx,(graphIn_iff a ux kx yy).mpr p⟩
  rintro ⟨k,kx,z⟩
  have m := (graphIn_iff a ux kx yy).mp z
  exact ⟨(V.laws.union_spec _ _).mpr ⟨V.pair k y,(V.laws.union_spec _ _).mpr
    ⟨V.ordered k y,m,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,
    (V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,_,m⟩


end IU13B2.Dyadic.InternalTree.Loom
