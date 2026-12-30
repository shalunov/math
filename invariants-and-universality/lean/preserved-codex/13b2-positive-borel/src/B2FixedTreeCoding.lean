import B2FixedTreeSlice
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

theorem fixedBoundOnto (m : V.Map f X Y) (u : V.Onto f X Y) : V.AtMost Y X := by
  obtain ⟨B,b⟩ := V.relate Y X (V.env f) (fun s => V.atPair (s 2) (s 1) (s 0)) (by sets16410)
  change V.Rel Y X B (fun y x => V.atPair f x y) at b
  obtain ⟨g,k,l⟩ := select b (by
    intro y v
    obtain ⟨x,w,rfl⟩ := u _ v
    exact ⟨x,w,(m.2 _ w).2⟩)
  refine ⟨g,k,?_⟩
  intro x y s t e
  rw [← map_at m (l _ s),← map_at m (l _ t),e]

/-- Range closure for a set of size at most the stipulated seed
    cardinal. This consequence uses length one only. -/
theorem fixedSmallSets (r : chartLists V X)
    (c : seedClosed V κ X) (u : V.AtMost B κ) (s : V.sub B X) : V.mem B X := by
  let n := V.succ V.empty
  have z := V.laws.infinity.1.1
  have nw := V.laws.infinity.1.2 _ z
  have nz := (V.mem_succ V.empty V.empty).mpr (.inr rfl)
  obtain ⟨D,d⟩ := V.map_space n κ
  obtain ⟨v,g⟩ := c _ _ nw d
  have l : V.AtMost κ D := by
    obtain ⟨P,p⟩ := V.relate κ D (V.env V.empty)
      (fun s => V.atPair (s 1) (s 2) (s 0)) (by sets16410)
    change V.Rel κ D P (fun i y => V.atPair y V.empty i) at p
    obtain ⟨f,m,b⟩ := select p (by
      intro x h
      obtain ⟨j,jm,w⟩ := IU1796.History.constant_graph n h
      exact ⟨_,(d _).mpr jm,by rw [← w _ nz]; exact (jm.2 _ nz).2⟩)
    refine ⟨f,m,?_⟩
    intro x y w t e
    have l := (d _).mp (m.2 _ w).1
    have a := b y t
    rw [← e] at a
    exact (map_at l (b x w)).symm.trans (map_at l a)
  by_cases a : ∃ y, V.mem y B
  · obtain ⟨f,m,onto⟩ := V.onto_of_small (V.trans u l) a
    have fx := g _ (fixedMapUp s m)
    obtain ⟨C,y,t⟩ := r.ranges _ fx
    suffices C = B from this ▸ y
    apply V.laws.ext
    intro x
    constructor
    · intro h
      have xt := r.trans _ y _ h
      obtain ⟨i,ix,o⟩ := (t _ xt).mp h
      exact (pair_domain m ((graphIn_iff r.trans fx ix xt).mp o)).2
    intro h
    obtain ⟨i,im,rfl⟩ := onto x h
    exact (t _ (s _ h)).mpr ⟨_,v _ im,(graphIn_iff r.trans fx (v _ im) (s _ h)).mpr (m.2 _ im).2⟩
  have t := V.laws.ext B V.empty (fun x => ⟨fun h => (a ⟨x,h⟩).elim,
    fun h => (V.laws.empty_spec _ h).elim⟩)
  rw [t]
  exact r.trans _ r.omega _ z

end IU13B2.Dyadic.InternalTree.Loom
