import B2ChartRequests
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


theorem chartAdjoins (V : ZFCModel.{0}) :
    chartRequires V (fun A => ∀ x y, V.mem x A → V.mem y A → V.mem (V.adjoin x y) A) := by
  apply (chartTwo (V := V) (fun z x y => ∀ t, V.mem t z ↔ V.mem t x ∨ t = y)
    (by sets16410)).weaken
  intro A h x y m n
  obtain ⟨z,za,e⟩ := h _ _ m n ⟨_,V.adjoin_iff x y⟩
  rw [← V.laws.ext z _ (fun t => (e t).trans (V.adjoin_iff x y t).symm)]
  exact za

theorem chartRestrict (m : V.Map f B X) (a : V.sub A B) (u : V.sub X Y) :
    ∃ k, V.Map k A Y ∧ ∀ x, V.mem x A → V.app k x = V.app f x := by
  obtain ⟨r,p⟩ := V.relate A Y (V.env f) (fun t => V.atPair (t 2) (t 0) (t 1))
    (by sets16410)
  change V.Rel A Y r (V.atPair f) at p
  obtain ⟨k,j,t⟩ := select p (fun x h => ⟨_,u _ (m.2 _ (a _ h)).1,(m.2 _ (a _ h)).2⟩)
  exact ⟨k,j,fun x h => (map_at m (t _ h)).symm⟩

theorem chartFinite (nats : V.sub V.omega A) (pairs : Fragment.Tuples V A)
    (adj : ∀ x y, V.mem x A → V.mem y A → V.mem (V.adjoin x y) A) :
    ∀ n, V.mem n V.omega → ∀ g, V.Map g n A → V.mem g A := by
  refine V.induct (V.env A) (fun s => ∀ g, V.Map g (s 0) (s 1) → V.mem g (s 1))
    (by sets16410) ?_ ?_
  · intro g m
    have h : g = V.empty := V.laws.ext _ _ (fun t => ⟨fun p => by
      obtain ⟨i,q,_⟩ := m.1 _ p
      exact (V.laws.empty_spec i q).elim,fun p => (V.laws.empty_spec _ p).elim⟩)
    exact h.symm ▸ nats _ V.laws.infinity.1.1
  intro n nw ih g m
  change V.Map g (V.succ n) A at m
  have le : V.sub n (V.succ n) := fun _ x => (V.mem_succ _ _).mpr (.inl x)
  have nn := (V.mem_succ n n).mpr (.inr rfl)
  obtain ⟨k,j,r⟩ := chartRestrict m le (fun _ x => x)
  have eq : g = V.adjoin k (V.ordered n (V.app g n)) := by
    refine V.laws.ext _ _ (fun x => (Iff.trans ?_ (V.adjoin_iff _ _ _).symm))
    constructor
    · intro z
      obtain ⟨a,ha,rfl⟩ := m.1 _ z
      rcases (V.mem_succ _ _).mp ha with l|rfl
      · rw [← r _ l]
        exact .inl (j.2 _ l).2
      exact .inr rfl
    rintro (z|rfl)
    · obtain ⟨a,ha,rfl⟩ := j.1 _ z
      rw [r _ ha]
      exact (m.2 _ (le _ ha)).2
    exact (m.2 _ nn).2
  rw [eq]
  exact adj _ _ (ih _ j) (pairs _ _ (nats _ nw) (m.2 _ nn).1)


end IU13B2.Dyadic.InternalTree.Loom
