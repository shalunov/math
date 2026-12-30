import B2FiberConstants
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
theorem fiberModel.elementary (d : fiberConstants V X T K p j) :
    Elementary V X T j := by
  have l := c₀.emptyIndex
  refine ⟨d.1,?_,?_⟩
  · intro x y a b e
    obtain ⟨s,m,u,k⟩ := d.2 _ a
    obtain ⟨t,n,v,h⟩ := d.2 _ b
    obtain ⟨i,r,z⟩ := c₀.extract l ((c₀.eqHit l m n).mp ((k.trans e).trans h.symm))
    exact (u _ r).symm.trans (z.trans (v _ r))
  intro n _ U U' u v Y Y' test s t a b z
  obtain ⟨R,w⟩ := c₀.relation u U'
  have read := ((fiberHolds.graph w).mp (test _ (c₀.closed u v w))).2.2
  obtain ⟨g,m,e⟩ := IU1796.History.constant_graph K a
  have r : fiberTuple V n X T U p V.empty K g t := by
    refine ⟨m,(v _).mp b,?_⟩
    intro i iw
    obtain ⟨h,l',y,eq⟩ := d.2 _ (((u _).mp a).2 _ iw).1
    exact ⟨_,⟨l',fun _ x => by rw [y _ x,e _ x]⟩,eq.trans (z _ iw).symm⟩
  refine Iff.trans ?_ (read _ _ _ _ l r)
  constructor
  · intro x
    refine ⟨K,fun _ h => h,l.hit,?_⟩
    intro i t'
    exact ⟨fun _ => by change V.mem (V.app g i) Y; rwa [e _ t'],fun _ => t'⟩
  intro h
  obtain ⟨i,t',y⟩ := c₀.extract l h
  exact e _ t' ▸ y

include c₀ in
theorem fiberModel.quotient (d : fiberConstants V X T K p j) :
    subtreeQuotient V X T j I K E F W p := by
  refine ⟨c₀.reps,c₀.map,c₀.onto,?_,?_⟩
  · exact c₀.mem
  intro x y b
  have a := (pair_domain d.1 b).1
  obtain ⟨g,m,z,w⟩ := d.2 _ a
  have l := c₀.emptyIndex
  refine ⟨_,l.label,_,c₀.highRow l.sub m,m,?_,_,?_,rfl⟩
  · intro i iw
    rw [← z _ iw]
    exact (m.2 _ iw).2
  rw [← map_at d.1 b,← w]
  exact (c₀.map.2 _ (c₀.rep l m)).2


end IU13B2.Dyadic.InternalTree.Loom
