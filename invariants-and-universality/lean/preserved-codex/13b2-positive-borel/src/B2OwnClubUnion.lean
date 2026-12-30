import B2OwnClubFence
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


theorem omegaOneGood.close_above (p : omegaOneGood V κ) (h : Inaccessible V κ)
    (t : markTower V κ B F X) (m : V.Map f κ κ) (d : V.mem a κ) :
    ∃ i, V.mem i κ ∧ V.mem a i ∧ shiftClosed V i ∧ closesGraph V f i := by
  obtain ⟨g,w,l⟩ := p.fence h t m
  obtain ⟨u,v,r⟩ := V.iterate w d
  obtain ⟨j,e,b⟩ := t.bound h.2.1 v
  have o := h.1.1
  obtain ⟨D,c⟩ := V.cut κ (push u (V.env V.omega)) (fun s =>
    ∃ n, V.mem n (s 2) ∧ ∃ y, V.atPair (s 1) n y ∧ V.mem (s 0) y) (by sets16410)
  change ∀ x, V.mem x D ↔ V.mem x κ ∧ ∃ n, V.mem n V.omega ∧ ∃ y, V.atPair u n y ∧ V.mem x y at c
  have low (x) (a : V.mem x D) : ∃ n, V.mem n V.omega ∧ V.mem x (V.app u n) := by
    obtain ⟨_,n,q,_,s,y⟩ := (c _).mp a
    exact ⟨n,q,(map_at v s).symm ▸ y⟩
  have down (n) (q : V.mem n V.omega) : V.sub (V.app u n) D :=
    fun x s => (c _).mpr ⟨o.1 _ (v.2 _ q).1 _ s,n,q,_,(v.2 _ q).2,s⟩
  have upper (n) (q : V.mem n V.omega) : V.sub (V.app g (V.app u n)) D := by
    have a := r.2 _ _ _ _ (v.2 _ q).2 (w.2 _ (v.2 _ q).1).2 rfl
    rw [← map_at v a]
    exact down _ (V.laws.infinity.1.2 _ q)
  have sub : V.sub D κ := fun _ a => ((c _).mp a).1
  have od : V.Ordinal D := by
    refine ⟨?_,fun _ a => o.2.1 _ (sub _ a),fun _ _ a b => o.2.2 _ _ (sub _ a) (sub _ b)⟩
    intro x a y b
    obtain ⟨n,z,s⟩ := low _ a
    exact down _ z _ (o.2.1 _ (v.2 _ z).1 _ s _ b)
  refine ⟨D,?_,?_,?_,?_⟩
  · apply (V.ord_compare od o).resolve_left
    intro s
    obtain ⟨n,z,l⟩ := low _ (s _ e)
    exact not_self (o.2.1 _ e _ (b _ z) _ l)
  · have y := upper _ V.laws.infinity.1.1
    rw [map_at v r.1] at y
    exact y _ (l _ d).1
  · intro x r y s
    have together : ∃ n, V.mem n V.omega ∧ V.mem x (V.app u n) ∧ V.mem y (V.app u n) := by
      rcases od.2.2 _ _ r s with t|t|t
      · obtain ⟨n,b,q⟩ := low _ r
        exact ⟨n,b,q,t ▸ q⟩
      · obtain ⟨n,b,q⟩ := low _ s
        exact ⟨n,b,o.2.1 _ (v.2 _ b).1 _ q _ t,q⟩
      obtain ⟨n,b,q⟩ := low _ r
      exact ⟨n,b,q,o.2.1 _ (v.2 _ b).1 _ q _ t⟩
    obtain ⟨n,b,q,p⟩ := together
    obtain ⟨i,z,_⟩ := l _ (v.2 _ b).1
    have up := o.2.1 _ (w.2 _ (v.2 _ b).1).1
    have le := up _ i
    obtain ⟨k,a,e⟩ := z _ (le _ q) _ (le _ p)
    exact ⟨_,upper _ b _ a,e⟩
  intro x r' y f'
  obtain ⟨n,z,q⟩ := low _ r'
  rw [← map_at m f']
  exact upper _ z _ ((l _ (v.2 _ z).1).2.2 _ q)

end IU13B2.Dyadic.InternalTree.Loom
