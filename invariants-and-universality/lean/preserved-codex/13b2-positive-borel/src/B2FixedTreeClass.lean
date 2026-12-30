import B2FixedTreeSource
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

/-- Model indices of the restricted ultrapower, using the original ambient
    quotient values as canonical class labels. Membership is restricted too. -/
structure fixedClass (a : localMove V δ W H κ ℓ θ R Y j A) (D B q : V.obj) : Prop where
  points : ∀ p, V.mem p D ↔ fixedSource a p
  values : V.sub B a.T
  quotient : V.Map q D B
  onto : V.Onto q D B
  agree : ∀ p, V.mem p D → V.app q p = V.app a.q p

theorem fixedSource.quotient (a : localMove V δ W H κ ℓ θ R Y j A) :
    ∃ D B q, fixedClass a D B q := by
  obtain ⟨D,p⟩ := fixedSource.build a
  have d : V.sub D a.W₀ := fun _ r => ((p _).mp r).sub
  obtain ⟨B,t⟩ := V.cut a.T (push D (V.env a.q))
    (fun s => ∃ x, V.mem x (s 1) ∧ V.atPair (s 2) x (s 0)) (by sets16410)
  change ∀ y, V.mem y B ↔ V.mem y a.T ∧ ∃ x, V.mem x D ∧ V.atPair a.q x y at t
  obtain ⟨q,m,g⟩ := chartRestrict a.edge.map d (fun _ w => w)
  refine ⟨D,B,q,p,fun _ r => ((t _).mp r).1,⟨m.1,?_⟩,?_,g⟩
  · intro x h
    refine ⟨(t _).mpr ⟨(m.2 _ h).1,x,h,?_⟩,(m.2 _ h).2⟩
    rw [g _ h]
    exact (a.edge.map.2 _ (d _ h)).2
  intro y w
  obtain ⟨_,x,h,e⟩ := (t _).mp w
  exact ⟨x,h,(g _ h).trans (map_at a.edge.map e)⟩

theorem fixedClass.atomic (c : fixedClass a₁ D B q)
    (p : V.mem x D) (u : V.mem y D) (b : Bool) (h : fixedFields V A b) :
    fixedReadIn V A a₁.E₂ x y b ↔ testAt V b (V.app q x) (V.app q y) := by
  rw [c.agree x p,c.agree y u]
  exact ((c.points _).mp p).atoms ((c.points _).mp u) b h

theorem fixedClass.founded (c : fixedClass a₁ D B q) :
    ∃ Z, V.Rel B B Z V.mem ∧ InternallyWellFounded V B Z ∧
    ∀ x y, V.mem x D → V.mem y D → fixedFields V A false →
      (V.atPair Z (V.app q x) (V.app q y) ↔ fixedReadIn V A a₁.E₂ x y false) := by
  obtain ⟨Z,t⟩ := V.relate B B (V.env B) (fun s => V.mem (s 0) (s 1)) (by sets16410)
  change V.Rel B B Z V.mem at t
  refine ⟨Z,t,?_,?_⟩
  · rintro C s ⟨y,m⟩
    obtain ⟨x,w,r⟩ := V.laws.foundation C (nonempty_set m)
    exact ⟨x,w,fun z v l => r z ((t.2 _ _ (s _ v) (s _ w)).mp l) v⟩
  intro x y p u h
  exact (t.2 _ _ (c.quotient.2 _ p).1 (c.quotient.2 _ u).1).trans
    (c.atomic p u false h).symm

end IU13B2.Dyadic.InternalTree.Loom
