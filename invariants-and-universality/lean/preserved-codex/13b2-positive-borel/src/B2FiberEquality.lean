import B2FiberHit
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


variable {g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (c₀ : fiberModel V η H σ H' A B X T f I K Z P E F W p ℓ)

include c₀ in
theorem fiberModel.singleton (m : V.Map g₀ D X) :
    ∃ g, V.Map g D X ∧ ∀ x, V.mem x D → V.app g x = V.pair (V.app g₀ x) (V.app g₀ x) := by
  obtain ⟨R,k⟩ := V.relate D X (V.env g₀) (fun s =>
    ∃ y, V.atPair (s 2) (s 0) y ∧ s 1 = V.pair y y) (by int16410)
  change V.Rel D X R (fun x z => ∃ y, V.atPair g₀ x y ∧ z = V.pair y y) at k
  obtain ⟨g,l,b⟩ := select k (fun x w => by
    have y := (m.2 _ w).1
    rw [c₀.second] at y
    have z := rank_pair_mem c₀.high c₀.later y y
    rw [← c₀.second] at z
    exact ⟨_,z,_,(m.2 _ w).2,rfl⟩)
  refine ⟨g,l,fun x w => ?_⟩
  obtain ⟨y,d,e⟩ := b _ w
  rwa [map_at m d]

include c₀ in
theorem fiberModel.memHit (i : fiberIndex V I K f a D) (m : V.Map g₀ D X)
    (n : V.Map g₁ D X) :
    V.mem (fiberValue V p g₀ a) (fiberValue V p g₁ a) ↔
      fiberHit V f a D (fun x => V.mem (V.app g₀ x) (V.app g₁ x)) := by
  obtain ⟨R,t,_,k⟩ := c₀.event i i m n
  obtain ⟨B,d⟩ := V.cut D (V.env R) (fun s => V.atPair (s 1) (s 0) (s 0)) (by int16410)
  change ∀ x, V.mem x B ↔ V.mem x D ∧ V.atPair R x x at d
  have b : V.sub B D := fun _ l => ((d _).mp l).1
  have w x (l : V.mem x D) := (d x).trans ((and_iff_right l).trans (k _ _ l l))
  exact (c₀.diagonal i m n b w).trans (fiberHit.cell b w).symm

include c₀ in
theorem fiberModel.eqHit (i : fiberIndex V I K f a D) (m : V.Map g₀ D X)
    (n : V.Map g₁ D X) :
    fiberValue V p g₀ a = fiberValue V p g₁ a ↔
      fiberHit V f a D (fun x => V.app g₀ x = V.app g₁ x) := by
  constructor
  · intro e
    obtain ⟨g,q,t⟩ := c₀.singleton n
    have l : V.mem (fiberValue V p g₁ a) (fiberValue V p g a) := by
      apply (c₀.memHit i n q).mpr
      refine ⟨D,fun _ w => w,i.hit,?_⟩
      intro x b
      dsimp only
      rw [t _ b,V.laws.pair_spec]
      exact ⟨fun _ => .inl rfl,fun _ => b⟩
    rw [← e] at l
    obtain ⟨S,z,u,d⟩ := (c₀.memHit i m q).mp l
    refine ⟨_,z,u,fun x w => (d _ w).trans ?_⟩
    dsimp only
    rw [t _ w,V.laws.pair_spec]
    exact ⟨fun a => a.elim id id,Or.inl⟩
  rintro ⟨R,v,w,t⟩
  obtain ⟨g,b,c⟩ := chartRestrict m v (fun _ z => z)
  exact (c₀.restrict i m b v w c).symm.trans
    (c₀.restrict i n b v w (fun _ z => (c _ z).trans ((t _ (v _ z)).mp z)))


end IU13B2.Dyadic.InternalTree.Loom
