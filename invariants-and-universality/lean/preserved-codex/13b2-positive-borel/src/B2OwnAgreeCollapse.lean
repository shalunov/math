import B2OwnAgreeImage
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


variable {S₀ : returnData V} {U' g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (q₀ : ownedQuotient V Z X j δ H A η k w T L p S₀)


include q₀ in
theorem ownedQuotient.agree (d : fiberConstants V X T S₀.K p i)
    (m : V.mem y S₀.L) : V.app p y = V.app S₀.q y := by
  have l := q₀.bridge.short
  have h := q₀.quotient d
  have inc := q₀.includes
  have tr := (innerEmbedding.ofFull (q₀.elementary d) q₀.path.target q₀.target).transitive
    q₀.domain q₀.bridge.core.source
  have back {r z} (m : V.mem r S₀.L) (u : V.mem z (V.app p r)) :
      ∃ x, V.mem x S₀.L ∧ V.app p x = z :=
    (q₀.image d).mp (tr _ ((q₀.image d).mpr ⟨_,m,rfl⟩) _ u)
  obtain ⟨R,r⟩ := V.cut T (push S₀.L (push p (V.env S₀.q))) (fun s =>
    ∃ x y, V.mem x (s 1) ∧ V.atPair (s 2) x (s 0) ∧ V.atPair (s 3) x y ∧ s 0 ≠ y) (by int16410)
  change ∀ a, V.mem a R ↔ V.mem a T ∧ ∃ x y, V.mem x S₀.L ∧ V.atPair p x a ∧ V.atPair S₀.q x y ∧ a ≠ y at r
  have enters : ∀ x, V.mem x S₀.L → V.app p x ≠ V.app S₀.q x → V.mem (V.app p x) R :=
    fun _ u n => (r _).mpr ⟨(h.map.2 _ (inc _ u)).1,_,_,u,(h.map.2 _ (inc _ u)).2,
      (l.map.2 _ u).2,n⟩
  by_contra ne
  have ex := enters _ m ne
  obtain ⟨a,e,w⟩ := V.laws.foundation R (by
    rintro rfl
    exact V.laws.empty_spec _ ex)
  obtain ⟨_,x,b,u,t,s,z⟩ := (r _).mp e
  rw [← map_at h.map t] at w z
  rw [← map_at l.map s] at z
  have same : ∀ i, V.mem i S₀.L → V.mem (V.app p i) (V.app p x) → V.app p i = V.app S₀.q i := by
    intro i v y'
    by_contra n
    exact w _ y' (enters _ v n)
  apply z
  apply V.laws.ext
  intro b'
  constructor
  · intro y'
    obtain ⟨i,v,rfl⟩ := back u y'
    rw [same i v y']
    exact (l.rule v u).mp ((h.rule (inc _ v) (inc _ u)).mpr y')
  intro y'
  obtain ⟨i,v,rfl⟩ := l.onto _ (q₀.bridge.core.target _ (l.map.2 _ u).1 _ y')
  have ap := (h.rule (inc _ v) (inc _ u)).mp ((l.rule v u).mpr y')
  rw [← same i v ap]
  exact ap


include q₀ in
theorem ownedQuotient.levelImage (d : fiberConstants V X T S₀.K p i) :
    V.app i A = S₀.B := by
  apply V.laws.ext
  intro z
  rw [q₀.image d]
  constructor
  · rintro ⟨x,m,rfl⟩
    rw [q₀.agree d m]
    exact (q₀.bridge.short.map.2 _ m).1
  intro t
  obtain ⟨x,m,rfl⟩ := q₀.bridge.short.onto _ t
  exact ⟨_,m,q₀.agree d m⟩

include q₀ in
theorem ownedQuotient.diagonalAgree (d : fiberConstants V X T S₀.K p i)
    (m : V.mem x A) : V.app i x = V.app S₀.f x := by
  have l := q₀.bridge.short
  obtain ⟨s',h,g,_,n,t,w,o,rfl⟩ := l.diagonal _ _ (q₀.bridge.core.graph.2 _ m).2
  have hit := q₀.constantCompare d (q₀.allRows h)
    (fixedMapUp q₀.sub n) (q₀.sub _ m) (fun _ v => map_at n (t _ v))
  exact hit.symm.trans ((q₀.agree d (pair_domain l.map o).1).trans (map_at l.map o))


end IU13B2.Dyadic.InternalTree.Loom
