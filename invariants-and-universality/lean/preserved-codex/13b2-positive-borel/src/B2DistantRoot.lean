import B2DistantForm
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


theorem ampleCarrier.smallRoster (h : ampleCarrier V δ W D) : omegaRosterClosed V D :=
  fun _ m => (h.stocks _ (rank_omega_mem h.large h.base)).rows (fun _ k => k) m

theorem ampleCarrier.chart (h : ampleCarrier V δ W (V.app H θ)) (o : V.Ordinal θ)
    (v : levels V θ H) : chartLists V (V.app H θ) := by
  have m := rank_omega_mem h.large h.base
  have l := h.stocks _ m
  have a := v.trans o (at_top _ _)
  refine ⟨a,h.contains _ m,?_,?_⟩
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
