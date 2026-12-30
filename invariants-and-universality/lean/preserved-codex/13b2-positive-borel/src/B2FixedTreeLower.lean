import B2FixedTreeMembership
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

/-- Order the domain by the supplied ordinal values. This relation is
    internally well founded even for an externally ill-founded model. -/
theorem fixedLower (m : V.Map r D θ) :
    ∃ μ, InternallyWellFounded V D μ ∧
      ∀ x y, V.mem x D → V.mem y D →
        (V.atPair μ x y ↔ V.mem (V.app r x) (V.app r y)) := by
  obtain ⟨μ,t⟩ := V.relate D D (V.env r)
    (fun s => ∃ a b, V.atPair (s 2) (s 0) a ∧ V.atPair (s 2) (s 1) b ∧ V.mem a b)
    (by sets16410)
  change V.Rel D D μ (fun x y => ∃ a b, V.atPair r x a ∧ V.atPair r y b ∧ V.mem a b) at t
  have l x y (xd : V.mem x D) (yd : V.mem y D) :
      V.atPair μ x y ↔ V.mem (V.app r x) (V.app r y) := by
    rw [t.2 _ _ xd yd]
    constructor
    · rintro ⟨a,b,p,q,h⟩
      rwa [map_at m p,map_at m q]
    exact fun w => ⟨_,_,(m.2 _ xd).2,(m.2 _ yd).2,w⟩
  refine ⟨μ,?_,l⟩
  rintro B s ⟨a,h⟩
  obtain ⟨C,p⟩ := V.cut θ (push B (V.env r))
    (fun u => ∃ x, V.mem x (u 1) ∧ V.atPair (u 2) x (u 0)) (by sets16410)
  change ∀ y, V.mem y C ↔ V.mem y θ ∧ ∃ x, V.mem x B ∧ V.atPair r x y at p
  have v x (u : V.mem x B) := (p _).mpr ⟨(m.2 _ (s _ u)).1,x,u,(m.2 _ (s _ u)).2⟩
  obtain ⟨b,g,z⟩ := V.laws.foundation C (fun e => V.laws.empty_spec _ (e ▸ v _ h))
  obtain ⟨_,x,u,q⟩ := (p _).mp g
  refine ⟨x,u,?_⟩
  intro y w t'
  apply z _ _ (v _ w)
  rw [← map_at m q]
  exact (l _ _ (s _ w) (s _ u)).mp t'

theorem fixedCompress (o : V.Ordinal θ) (m : V.Map r D θ) :
    ∃ α f, V.Ordinal α ∧ V.Map f D α ∧ V.Onto f D α ∧
      ∀ x y, V.mem x D → V.mem y D →
        V.mem (V.app r x) (V.app r y) → V.mem (V.app f x) (V.app f y) := by
  obtain ⟨μ,h,l⟩ := fixedLower m
  obtain ⟨α,f,c,a⟩ := actual_internal_collapse_total h
  have b := c.2.1.map
  have p x (u : V.mem x D) v :
      V.mem v (V.app f x) ↔ ∃ y, V.mem y D ∧ V.mem (V.app r y) (V.app r x) ∧ v = V.app f y := by
    rw [c.2.2.2 _ _ (b.2 _ u).2]
    constructor
    · rintro ⟨y,w,t,s⟩
      exact ⟨_,w,(l _ _ w u).mp t,(map_at b s).symm⟩
    rintro ⟨y,w,t,rfl⟩
    exact ⟨_,w,(l _ _ w u).mpr t,(b.2 _ w).2⟩
  have d x y (u : V.mem x D) (v : V.mem y D) (w : V.mem (V.app r x) (V.app r y)) :=
    (p _ v _).mpr ⟨_,u,w,rfl⟩
  refine ⟨α,f,⟨?_,?_,?_⟩,b,a,d⟩
  · intro v w t s
    obtain ⟨x,u,rfl⟩ := a _ w
    obtain ⟨y,z,_,rfl⟩ := (p _ u _).mp s
    exact (b.2 _ z).1
  · intro v w t s u q
    obtain ⟨x,i,rfl⟩ := a _ w
    obtain ⟨y,j,g,rfl⟩ := (p _ i _).mp s
    obtain ⟨z,k,m',rfl⟩ := (p _ j _).mp q
    exact d _ _ k i (o.2.1 _ (m.2 _ i).1 _ g _ m')
  intro x y u v
  obtain ⟨i,g,rfl⟩ := a _ u
  obtain ⟨j,k,rfl⟩ := a _ v
  rcases o.2.2 _ _ (m.2 _ g).1 (m.2 _ k).1 with s|s|s
  · left
    apply V.laws.ext
    intro z
    rw [p _ g,p _ k,s]
  · exact .inr (.inl (d _ _ g k s))
  exact .inr (.inr (d _ _ k g s))

end IU13B2.Dyadic.InternalTree.Loom
