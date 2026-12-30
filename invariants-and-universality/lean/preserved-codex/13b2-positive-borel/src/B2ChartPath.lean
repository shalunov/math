import B2ChartAttempts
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


/-- All ancestors of k, in their order, including k. -/
def chartPath (V : ZFCModel.{0}) (w z I k n p : V.obj) :=
  V.mem n w ∧ V.mem z n ∧ V.Map p n w ∧ V.atPair p z z ∧
    (∀ u v x y, V.mem u v → V.atPair p u x → V.atPair p v y → V.atPair I x y) ∧
    ∀ i, TreeStep V I i k ↔ ∃ l, V.atPair p l i

theorem chartAppend (m : V.Map p n V.omega) (u : V.mem y V.omega) :
    ∃ q, V.Map q (V.succ n) V.omega ∧ ∀ k x,
      V.atPair q k x ↔ V.atPair p k x ∨ k = n ∧ x = y := by
  let q := V.adjoin p (V.ordered n y)
  have a k x : V.atPair q k x ↔ V.atPair p k x ∨ k = n ∧ x = y := by
    change V.mem (V.ordered k x) (V.adjoin p (V.ordered n y)) ↔ _
    rw [V.adjoin_iff]
    exact or_congr Iff.rfl ⟨ordered_inj (M := V),by rintro ⟨rfl,rfl⟩; rfl⟩
  refine ⟨q,LevyGraph.map ⟨?_,?_⟩,a⟩
  · intro t b
    rcases (V.adjoin_iff _ _ _).mp b with c|rfl
    · obtain ⟨i,g,rfl⟩ := m.1 _ c
      exact ⟨_,_,(V.mem_succ _ _).mpr (.inl g),(m.2 _ g).1,rfl⟩
    exact ⟨_,_,(V.mem_succ _ _).mpr (.inr rfl),u,rfl⟩
  intro i w
  rcases (V.mem_succ _ _).mp w with l|rfl
  · refine ⟨_,(m.2 _ l).1,(a _ _).mpr (.inl (m.2 _ l).2),?_⟩
    intro x h
    rcases (a _ _).mp h with z|⟨rfl,_⟩
    · exact (map_at m z).symm
    exact (IU16410.not_self V _ l).elim
  refine ⟨_,u,(a _ _).mpr (.inr ⟨rfl,rfl⟩),?_⟩
  intro x h
  rcases (a _ _).mp h with z|b
  · exact (IU16410.not_self V _ (pair_domain m z).1).elim
  exact b.2

theorem chartTree.singleton (d : chartTree V L I J U F) :
    ∃ n p, chartPath V V.omega V.empty I V.empty n p := by
  have m : V.Map V.empty V.empty V.omega := ⟨fun _ l => (V.laws.empty_spec _ l).elim,
    fun _ l => (V.laws.empty_spec _ l).elim⟩
  have z := V.laws.infinity.1.1
  obtain ⟨p,b,r⟩ := chartAppend m z
  have e := (r _ _).mpr (.inr ⟨rfl,rfl⟩)
  refine ⟨_,p,V.laws.infinity.1.2 _ z,(V.mem_succ _ _).mpr (.inr rfl),b,e,?_,?_⟩
  · intro i j x y ij _ b'
    have t := ((r _ _).mp b').resolve_left (V.laws.empty_spec _)
    exact (V.laws.empty_spec _ (t.1 ▸ ij)).elim
  intro i
  constructor
  · rintro (rfl|l)
    · exact ⟨_,e⟩
    exact (V.laws.empty_spec _ (d.forward _ _ l)).elim
  rintro ⟨k,l⟩
  exact .inl (((r _ _).mp l).resolve_left (V.laws.empty_spec _)).2


end IU13B2.Dyadic.InternalTree.Loom
