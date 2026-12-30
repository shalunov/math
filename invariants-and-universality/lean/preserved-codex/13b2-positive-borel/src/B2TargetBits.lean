import B2SeedCardinality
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

/-- The fixed points of one map on the singleton-coordinate domain
    refute the entire family of proposed membership codes. -/
theorem targetBits (sub : V.sub D T) (z : V.mem V.empty T)
    (nonzero : ∀ t, V.mem t D → t ≠ V.empty)
    (p : V.Product I (V.power P) U)
    (size : V.AtMost U D) (jm : V.Map j A Y) (sm : V.sub (V.power P) A) :
    ∃ y, V.Map y D T ∧
      ∀ s C, V.mem s I → V.mem C (V.power P) →
      ¬ (∀ x, V.mem x D → (V.atPair y x x ↔ V.atPair (V.app j C) s x)) := by
  obtain ⟨b,m,i⟩ := size
  obtain ⟨E,h⟩ := V.cut D (push b (push U (V.env j)))
    (fun v => ∃ w s C r, V.mem w (v 2) ∧ w = V.ordered s C ∧ V.atPair (v 1) w (v 0) ∧
      V.atPair (v 3) C r ∧ ¬V.atPair r s (v 0)) (by sets16410)
  change ∀ x, V.mem x E ↔ V.mem x D ∧ ∃ w s C r, V.mem w U ∧
    w = V.ordered s C ∧ V.atPair b w x ∧ V.atPair j C r ∧ ¬ V.atPair r s x at h
  obtain ⟨R,r⟩ := V.relate D T (V.env E) (fun u => u 0 = u 1 ↔ V.mem (u 0) (u 2))
    (by sets16410)
  change V.Rel D T R (fun x y => x = y ↔ V.mem x E) at r
  obtain ⟨y,t,a⟩ := select r (by
    intro x v
    by_cases w : V.mem x E
    · exact ⟨x,sub _ v,iff_of_true rfl w⟩
    exact ⟨V.empty,z,iff_of_false (nonzero _ v) w⟩)
  have test (x) (v : V.mem x D) : V.mem x E ↔ V.atPair y x x := by
    rw [←a x v]
    exact ⟨fun eq => (show V.atPair y x (V.app y x) from (t.2 _ v).2) |> fun k => by rwa [←eq] at k,fun l => (map_at t l).symm⟩
  refine ⟨y,t,?_⟩
  intro s C v c hit
  have w := (product_entry p _ _).mpr ⟨v,c⟩
  obtain ⟨x,q⟩ := m.2 _ w
  have pair := (test _ x).trans (hit _ x)
  have no (d : V.mem (V.app b (V.ordered s C)) E) : False := by
    obtain ⟨_,w',s',C',r,v',rfl,e,l,n⟩ := (h _).mp d
    obtain ⟨rfl,rfl⟩ := ordered_inj (i _ _ v' w (map_at m e))
    rw [← map_at jm l] at n
    exact n (pair.mp d)
  exact no ((h _).mpr ⟨x,_,s,C,_,w,rfl,q,(jm.2 _ (sm _ c)).2,fun u => no (pair.mpr u)⟩)


end IU13B2.Dyadic.InternalTree.Loom
