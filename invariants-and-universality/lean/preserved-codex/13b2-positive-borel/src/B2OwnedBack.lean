import B2OwnedRange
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


theorem ownedTransportGraph (e : V.Map p B A) (u : V.Map f D B) (w : V.Map j D A)
    (q : ∀ k, V.mem k D → ∃ y, V.atPair f k y ∧ ∃ z, V.atPair j k z ∧ V.atPair p y z) :
    transportGraph V p f j := by
  intro k z
  constructor
  · intro a
    obtain ⟨y,v,z',g,h⟩ := q _ (pair_domain w a).1
    exact ⟨_,v,(show z' = z from (map_at w g).symm.trans (map_at w a)) ▸ h⟩
  rintro ⟨y,v,h⟩
  obtain ⟨y',v',z',g,h'⟩ := q _ (pair_domain u v).1
  have eq := (map_at u v').symm.trans (map_at u v)
  subst y'
  exact (show z' = z from (map_at e h').symm.trans (map_at e h)) ▸ g

theorem ownedDiagram.data (d : ownedDiagram V X U K b A) (m : V.Map b U L)
    (r : subtreeRoster V X I K E L) (u : ownedTable V X A f K I E)
    (l : subtreeRoster V A I K E W) :
    ∃ B p, smallDiagram V B A p ∧ ∀ i, V.mem i U → transportBound V B (V.app b i) ∧
      ∃ y, V.mem y W ∧ transportCode V p (V.app b i) y := by
  obtain ⟨B,_,p,_,⟨g,j⟩,z,c⟩ := d
  have h {x y} (a : V.mem x B) (s : V.mem y B) :
      (V.app p x = V.app p y → x = y) ∧
      (V.mem (V.app p x) (V.app p y) ↔ V.mem x y) := by
    obtain ⟨_,e,_,n,t⟩ := j _ a _ s
    rwa [map_at g e,map_at g n]
  refine ⟨_,_,⟨g,fun _ _ a s => (h a s).1,fun _ _ a s => (h a s).2⟩,?_⟩
  intro i a
  obtain ⟨x,e,y,s,o,t⟩ := z _ a
  have bnd : transportBound V B (V.app b i) := by
    intro fn v eq
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) (eq.symm.trans ((map_at m e).trans o))
    exact t
  obtain ⟨fn,v,D,C,eq,n,hv,l₀,l₁,l₂,m'⟩ := r.entry (m.2 _ a).1
  have k : V.Map fn D B :=
    ⟨m'.1,fun _ w => ⟨bnd _ _ eq _ _ (m'.2 _ w).2,(m'.2 _ w).2⟩⟩
  obtain ⟨g',low,w,read⟩ := c _ (u.inDomain l₀).1 l₂ _ n k
  exact ⟨bnd,_,(l.2 _ low _ hv).mpr ⟨_,_,l₀,l₁,l₂,w⟩,_,_,_,eq,rfl,
    ownedTransportGraph g k w read⟩

end IU13B2.Dyadic.InternalTree.Loom
