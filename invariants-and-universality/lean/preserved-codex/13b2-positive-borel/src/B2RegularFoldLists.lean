import B2RegularFoldBounded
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


def foldRange (V : ZFCModel.{0}) (X : V.obj) :=
  ∀ u, V.mem u X → ∃ r, V.mem r X ∧ ∀ y, V.mem y X →
    (V.mem y r ↔ ∃ k, V.mem k X ∧ V.atPair u k y)

theorem foldRange.bounded (V : ZFCModel.{0}) (x : Nat) :
    relativeTicket V (fun _ s => foldRange V (s x)) := by
  unfold foldRange
  repeat' first | apply relativeTicket.hit | apply relativeTicket.inside | apply relativeTicket.atPair |
    apply relativeTicket.mem | apply relativeTicket.iff

theorem foldRange.ranges (t : V.isTrans X) (a : foldRange V X) : chartRanges V X := by
  intro u m
  obtain ⟨r,h,b⟩ := a _ m
  exact ⟨r,h,fun y p => (b _ p).trans (exists_congr (fun k => and_congr_right
    (fun q => (graphIn_iff t m q p).symm)))⟩

theorem rowLimit.ranges (l : rowLimit V θ L) : foldRange V (V.app L θ) := by
  have t := l.levelsOk.trans l.ord (at_top _ _)
  intro u m
  obtain ⟨i,q,d⟩ := (l.levelsOk.2 _ (at_top _ _) _).mp m
  obtain ⟨r,h⟩ := V.cut (V.app L i) (V.env u)
    (fun s => ∃ k, V.atPair (s 1) k (s 0)) (by sets16410)
  change ∀ y, V.mem y r ↔ V.mem y (V.app L i) ∧ ∃ k, V.atPair u k y at h
  refine ⟨r,rank_subset_mem l.levelsOk (column_level l.levelsOk q)
    (fun _ z => ((h _).mp z).1),?_⟩
  intro y _
  rw [h]
  constructor
  · rintro ⟨_,k,a⟩
    exact ⟨k,(sharp_ambient_ordered_mem_fields t (t _ m _ a)).1,a⟩
  rintro ⟨k,_,a⟩
  exact ⟨(sharp_ambient_ordered_mem_fields (l.levelsOk.trans l.ord (below_top q)) (d _ a)).2,_,a⟩

end IU13B2.Dyadic.InternalTree.Loom
