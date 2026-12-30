import B2OwnShiftCollapse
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


theorem wordCollapse.equality (c : wordCollapse V U R T π)
    (q : wordCongruence V U R) (a : V.mem x U) (b : V.mem y U) :
    V.app π x = V.app π y ↔ wordTwin V U R x y := by
  constructor
  · intro e
    obtain ⟨D,t⟩ := V.cut U (push U (push R (V.env π))) (fun s =>
      ∃ y z, V.mem y (s 1) ∧ V.atPair (s 3) (s 0) z ∧ V.atPair (s 3) y z ∧
        ¬wordTwin V (s 1) (s 2) (s 0) y) (by unfold wordTwin; sets16410)
    change ∀ x, V.mem x D ↔ V.mem x U ∧ ∃ y z, V.mem y U ∧
      V.atPair π x z ∧ V.atPair π y z ∧ ¬wordTwin V U R x y at t
    have put (x y) (u : V.mem x U) (v : V.mem y U) (e : V.app π x = V.app π y)
        (n : ¬wordTwin V U R x y) : V.mem x D :=
      (t _).mpr ⟨u,y,_,v,(c.map.2 _ u).2,e.symm ▸ (c.map.2 _ v).2,n⟩
    by_contra h
    obtain ⟨j,d,l⟩ := c.wf D (fun _ d => ((t _).mp d).1) ⟨_,put _ _ a b e h⟩
    obtain ⟨u,k,z,v,m,n,w⟩ := (t _).mp d
    have eq := (map_at c.map m).trans (map_at c.map n).symm
    apply w
    intro r h
    have lift (i) (rj : V.atPair R i j) (p : V.mem i U) (g : V.app π i = V.app π r) :
        wordTwin V U R i r := by
      by_contra s
      exact l i (put _ _ p h g s) rj
    constructor
    · intro rj
      have z := (c.edge _ u _).mpr ⟨_,h,rj,rfl⟩
      rw [eq] at z
      obtain ⟨i,p,rk,g⟩ := (c.edge _ v _).mp z
      have ti : wordTwin V U R r i := by
        by_contra s
        exact l r (put _ _ h p g.symm s) rj
      exact (q _ _ h p ti _ v).mpr rk
    intro rk
    have z := (c.edge _ v _).mpr ⟨_,h,rk,rfl⟩
    rw [← eq] at z
    obtain ⟨i,p,rj,g⟩ := (c.edge _ u _).mp z
    exact (q _ _ p h (lift i rj p g) _ u).mp rj
  intro h
  apply V.laws.ext
  intro z
  rw [c.edge _ a _,c.edge _ b _]
  exact ⟨fun ⟨i,v,l,d⟩ => ⟨i,v,(h _ v).mp l,d⟩,fun ⟨i,v,l,d⟩ => ⟨i,v,(h _ v).mpr l,d⟩⟩

theorem wordCollapse.membership (c : wordCollapse V U R T π) (q : wordCongruence V U R)
    (a : V.mem x U) (b : V.mem y U) : V.mem (V.app π x) (V.app π y) ↔ V.atPair R x y := by
  rw [c.edge _ b _]
  constructor
  · rintro ⟨i,u,l,e⟩
    exact (q _ _ u a ((c.equality q u a).mp e) _ b).mp l
  exact fun w => ⟨_,a,w,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
