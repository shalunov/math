import B2ChartGraph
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


theorem chartOn.square (p : chartOn V f X π) (q : chartOn V f Y σ)
    (h : chartHull V P A T f) (xa : V.mem X A) (ya : V.mem Y A) (ja : V.mem j A)
    (m : V.Map j X Y) (x : V.obj) (z : V.mem x (V.app f X)) :
    V.app σ (V.app (V.app f j) x) = V.app j (V.app π x) := by
  obtain ⟨a,u,r,rfl⟩ := h.back xa z
  rw [h.eval xa ya ja m u r,p.read h u r xa,q.read h (h.entry m ja u r) (m.2 _ r).1 ya]

theorem chartOn.down (p : chartOn V f X π) (q : chartOn V f Y σ)
    (h : chartHull V P A T f) (xa : V.mem X A) (ya : V.mem Y A) (ja : V.mem j A)
    (m : Elementary V X Y j) :
    Elementary V (V.app f X) (V.app f Y) (V.app f j) := by
  have l := h.map xa ya ja m.1
  have r := q.elementary h ya
  obtain ⟨w,e,d⟩ := actual_elementary_composition (p.elementary h xa) m
  have u x (z : V.mem x (V.app f X)) :
      V.app w x = V.app σ (V.app (V.app f j) x) :=
    (d _ z).trans (p.square q h xa ya ja m.1 x z).symm
  obtain ⟨k,b,t⟩ := shiftCancel e r (fun _ z => ⟨_,(l.2 _ z).1,u _ z⟩)
  have eq := V.map_ext b.1 l (fun x z =>
    r.2.1 _ _ (b.1.2 _ z).1 (l.2 _ z).1 ((t _ z).symm.trans (u _ z)))
  exact eq ▸ b

theorem chartHull.series (h : chartHull V P A T f)
    (la : V.mem L A) (l : V.Map L V.omega U) :
    ∃ C B, V.Map C V.omega B ∧
      ∀ i, V.mem i V.omega → chartOn V f (V.app L i) (V.app C i) := by
  obtain ⟨K,k⟩ := V.cartesian T A
  obtain ⟨R,r⟩ := V.relate V.omega (V.power K) (push L (V.env f))
    (fun s => ∃ X D, V.atPair (s 2) (s 0) X ∧ V.atPair (s 3) X D ∧
      V.Map (s 1) D X ∧ ∀ x y, V.atPair (s 1) x y → V.atPair (s 3) y x) (by sets16410)
  change V.Rel V.omega (V.power K) R (fun i j => ∃ X D, V.atPair L i X ∧ V.atPair f X D ∧
      V.Map j D X ∧ ∀ x y, V.atPair j x y → V.atPair f y x) at r
  obtain ⟨C,m,t⟩ := select r (by
    intro i z
    have a := h.entry l la (h.nats _ z) z
    obtain ⟨π,p⟩ := h.make a
    refine ⟨π,(V.laws.power_spec _ _).mpr ?_,_,_,(l.2 _ z).2,(h.c.maps.1.2 _ a).2,p.1,?_⟩
    · intro x u
      obtain ⟨y,w,rfl⟩ := p.1.1 _ u
      exact (k _).mpr ⟨_,_,h.c.transitive _ (h.c.maps.1.2 _ a).1 _ w,(p.lands h w).1,rfl⟩
    intro x y b
    exact (map_at p.1 b) ▸ p.2 _ (pair_domain p.1 b).1)
  refine ⟨C,_,m,?_⟩
  intro i z
  obtain ⟨X,D,u,v,j,b⟩ := t _ z
  rw [map_at l u]
  unfold chartOn
  rw [map_at h.c.maps.1 v]
  exact ⟨j,fun x w => b _ _ (j.2 x w).2⟩


end IU13B2.Dyadic.InternalTree.Loom
