import B2FixedTreeInternal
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

/-- Exactly the partial functions of the predecessor in the ambient
    representative stock. The label remains a coordinate of the extender. -/
def fixedSource (a : localMove V δ W H κ ℓ θ R Y j A) (p : V.obj) :=
  ∃ g s D B, V.mem g A ∧ V.mem s a.I ∧ PartialFunctionOn V a.K A g D ∧
    V.atPair a.E₁ D B ∧ V.mem s B ∧ p = V.ordered g s

theorem fixedSource.sub (v : fixedSource a₁ p) : V.mem p a₁.W₀ := by
  obtain ⟨g,s,D,B,_,i,h,u,t,rfl⟩ := v
  exact (a₁.edge.reps _).mpr
    ⟨_,_,_,_,(a₁.edge.partials _).mpr ⟨_,h⟩,i,h,u,t,rfl⟩

theorem fixedSource.build (a : localMove V δ W H κ ℓ θ R Y j A) :
    ∃ D, ∀ p, V.mem p D ↔ fixedSource a p := by
  obtain ⟨D,b⟩ := V.cut a.W₀ (V.env A)
    (fun s => ∃ g x, s 0 = V.ordered g x ∧ V.mem g (s 1)) (by sets16410)
  change ∀ p, V.mem p D ↔ V.mem p a.W₀ ∧ ∃ g x, p = V.ordered g x ∧ V.mem g A at b
  refine ⟨D,?_⟩
  intro p
  rw [b]
  constructor
  · rintro ⟨m,g,x,rfl,w⟩
    obtain ⟨_,_,_,_,_,l,h,v,t,u⟩ := (a.edge.reps _).mp m
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) u
    exact ⟨_,_,_,_,w,l,h,v,t,rfl⟩
  intro m
  refine ⟨m.sub,?_⟩
  obtain ⟨g,x,_,_,w,_,_,_,_,rfl⟩ := m
  exact ⟨_,_,rfl,w⟩

theorem fixedSource.domain (p : fixedSource a₁ (V.ordered f x))
    (h : fixedFields V A true) :
    V.mem f A ∧ ∃ D B, V.mem D A ∧ V.sub D a₁.K ∧ V.Map f D A ∧
      V.atPair a₁.E₁ D B ∧ V.mem x B := by
  obtain ⟨_,_,_,_,g,_,q,t,u,v⟩ := p
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) v
  exact ⟨g,_,_,h.domain g q.2.map,q.1,q.2.map,t,u⟩

def fixedReadIn (V : ZFCModel.{0}) (A E x y : V.obj) (b : Bool) :=
  ∃ f g s t D B, x = V.ordered f s ∧ y = V.ordered g t ∧
    V.mem D A ∧ ShortBinaryTest V f g D b ∧ V.atPair E D B ∧ V.mem (V.ordered s t) B

theorem fixedSource.atoms (p : fixedSource a₁ x) (q : fixedSource a₁ y)
    (b : Bool) (h : fixedFields V A b) :
    fixedReadIn V A a₁.E₂ x y b ↔ testAt V b (V.app a₁.q x) (V.app a₁.q y) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,m⟩ :=
    actual_aligned_chosen a₁.issuer a₁.before a₁.after a₁.step.1 a₁.edge
  rw [← m.atomic _ _ p.sub q.sub b]
  constructor
  · rintro ⟨f,g,s,t,D,B,u,v,_,r,e,i⟩
    exact ⟨f,g,s,t,D,B,u,v,r,e,i⟩
  rintro ⟨f,g,s,t,D,B,u,v,r,e,i⟩
  obtain ⟨_,_,_,_,w,_,_,_,_,u'⟩ := p
  obtain ⟨_,_,_,_,z,_,_,_,_,v'⟩ := q
  obtain ⟨rfl,_⟩ := ordered_inj (M:=V) (u.symm.trans u')
  obtain ⟨rfl,_⟩ := ordered_inj (M:=V) (v.symm.trans v')
  exact ⟨_,_,_,_,_,_,u,v,h.test w z r,r,e,i⟩

end IU13B2.Dyadic.InternalTree.Loom
