import B2RegularGood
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



theorem stageTower.shift (e : Elementary V X Y j) (a : V.isTrans X) (b : V.isTrans Y)
    (m : V.mem x X) : stageTower V X ↔ stageTower V Y :=
  (innerEmbedding.ofFull e a b).read (stageTower.ticket V) (V.env x) (fun _ => m)

theorem fixedFrame.towers (d : fixedFrame V L I J U F)
    (h : Inaccessible V κ) (v : IU13B1.Large.levels V κ H) (x : V.app L V.empty = V.app H κ)
    (nw : V.mem n V.omega) : stageTower V (V.app L n) := by
  have z := V.laws.infinity.1.1
  obtain ⟨b,u⟩ := d.diagram.arrow _ _ z nw (d.root _ nw)
  have t := d.diagram.admissible _ _ _ z nw (d.root _ nw) u
  rw [x] at t
  exact (stageTower.shift t (v.trans h.1.1 (at_top _ _)) (d.diagram.ranks _ nw)
    (rank_omega_mem h v)).mp (stageTower.rank h v)

def stageSegments (V : ZFCModel.{0}) (L U α D : V.obj) :=
  V.Map D V.omega (V.sUnion U) ∧
    ∀ i, V.mem i V.omega → V.mem (V.app D i) (V.app L i) ∧
      stageLevel V (V.app L i) (V.app α i) (V.app D i) ∧ V.isTrans (V.app D i)

theorem fixedDrop.segments (d : fixedDrop V L I J U α)
    (m : V.Map L V.omega U) (q : ∀ n, V.mem n V.omega → stageTower V (V.app L n)) :
    ∃ D, stageSegments V L U α D := by
  obtain ⟨B,r⟩ := V.relate V.omega (V.sUnion U) (push L (V.env α))
    (fun s => ∃ X a, V.atPair (s 2) (s 0) X ∧ V.atPair (s 3) (s 0) a ∧
      V.mem (s 1) X ∧ stageLevel V X a (s 1) ∧ V.isTrans (s 1))
    (by unfold stageLevel rowLevels IU16410.Sets.isTrans; sets16410)
  change V.Rel V.omega (V.sUnion U) B (fun i y => ∃ X a, V.atPair L i X ∧ V.atPair α i a ∧
    V.mem y X ∧ stageLevel V X a y ∧ V.isTrans y) at r
  obtain ⟨D,w,e⟩ := select r (by
    intro n nw
    obtain ⟨a,b,c,t,_⟩ := q _ nw _ (d.2.1 _ nw).1 (d.2.1 _ nw).2
    exact ⟨_,(V.laws.union_spec _ _).mpr ⟨_,(m.2 _ nw).1,b⟩,
      _,_,(m.2 _ nw).2,(d.1.2 _ nw).2,b,c,t⟩)
  refine ⟨_,w,fun i iw => ?_⟩
  obtain ⟨_,_,u,v,h⟩ := e _ iw
  rwa [map_at m u,map_at d.1 v]


end IU13B2.Dyadic.InternalTree.Loom
