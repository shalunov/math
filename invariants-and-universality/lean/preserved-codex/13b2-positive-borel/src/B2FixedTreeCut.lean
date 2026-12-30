import B2FixedTreeFrame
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

theorem fixedFrame.cut (d : fixedFrame V L I J U F)
    (qx : V.mem Q (V.app L V.empty)) (tq : V.isTrans Q) :
    ∃ L', fixedLevels V L I J U F Q L' := by
  let z := V.laws.infinity.1.1
  have g := d.diagram
  obtain ⟨B,t⟩ := V.relate V.omega (V.sUnion U)
    (push J (push Q (V.env V.empty)))
    (fun s => ∃ j, StageArrow V (s 2) (s 4) (s 0) j ∧ V.atPair j (s 3) (s 1))
    (by unfold StageArrow; sets16410)
  change V.Rel V.omega (V.sUnion U) B
    (fun k y => ∃ j, StageArrow V J V.empty k j ∧ V.atPair j Q y) at t
  obtain ⟨L',m,u⟩ := select t (by
    intro k w
    obtain ⟨j,a⟩ := g.arrow _ _ z w (d.root _ w)
    have h := (g.admissible _ _ _ z w (d.root _ w) a).1.2 _ qx
    exact ⟨_,(V.laws.union_spec _ _).mpr ⟨_,(d.levels.2 _ w).1,h.1⟩,j,a,h.2⟩)
  have v k j (kw : V.mem k V.omega) (h : StageArrow V J V.empty k j) :
      V.app j Q = V.app L' k := by
    obtain ⟨l,t',r⟩ := u _ kw
    rw [← g.unique _ _ _ _ h t'] at r
    exact map_at (g.admissible _ _ _ z kw (d.root _ kw) h).1 r
  refine ⟨L',d,m,?_,?_,?_,?_⟩
  · obtain ⟨j,a,_⟩ := u _ z
    rw [← v _ _ z a]
    exact fixedReflexive g z a _ qx
  · intro i iw
    obtain ⟨j,a,_⟩ := u _ iw
    rw [← v _ _ iw a]
    exact ((g.admissible _ _ _ z iw (d.root _ iw) a).1.2 _ qx).1
  · intro i iw
    obtain ⟨j,a,_⟩ := u _ iw
    rw [← v _ _ iw a]
    exact (g.admissible _ _ _ z iw (d.root _ iw) a).map_trans (g.ranks _ iw) qx tq
  intro i k j iw kw p a
  obtain ⟨f,b,_⟩ := u _ iw
  obtain ⟨r,c,_⟩ := u _ kw
  rw [← v _ _ iw b,← v _ _ kw c]
  exact (g.cocycle _ _ _ _ _ _ z iw kw (d.root _ iw) p b a c Q qx).symm

def fixedPart (V : ZFCModel.{0}) (X j f : V.obj) :=
  ∀ t, V.mem t f ↔ ∃ x y, V.mem x X ∧ V.atPair j x y ∧ t = V.ordered x y

theorem fixedPart.unique (a : fixedPart V X j f) (b : fixedPart V X j k) : f = k :=
  V.laws.ext _ _ (fun t => (a t).trans (b t).symm)

theorem fixedPart.sub (p : fixedPart V X j f) : V.sub f j := by
  intro t u
  obtain ⟨_,_,_,b,rfl⟩ := (p _).mp u
  exact b

end IU13B2.Dyadic.InternalTree.Loom
