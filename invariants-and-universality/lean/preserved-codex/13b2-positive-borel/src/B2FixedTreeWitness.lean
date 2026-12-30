import B2FixedTreeSelect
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

theorem fixedExtract.bound {g r s t : V.obj} (h : fixedExtract V K f g r s t y) :
    V.mem y (V.sUnion (V.sUnion (V.sUnion f))) := by
  obtain ⟨i,_,_,u,q,_,_,_,_,_,p,_⟩ := h
  exact (V.laws.union_spec _ _).mpr ⟨_,(V.laws.union_spec _ _).mpr
    ⟨_,(V.laws.union_spec _ _).mpr ⟨_,q,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,
      (V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,p⟩

theorem fixedSelect.rank (h : Inaccessible V η) (v : levels V η H) :
    fixedSelect V (V.app H η) := by
  intro K k f a g _ r _ s _
  have l := rank_union_mem h v (rank_union_mem h v (rank_union_mem h v a))
  let B := V.adjoin (V.sUnion (V.sUnion (V.sUnion f))) V.empty
  have x := v.trans h.1.1 (at_top _ _)
  have b : V.mem B (V.app H η) := (chartBase.rank h v).insert.value x l
    (x _ (rank_omega_mem h v) _ V.laws.infinity.1.1)
  obtain ⟨D,t⟩ := V.relate K B (push K (push f (push g (push r (V.env s)))))
    (fun u => ∀ z, fixedExtract V (u 2) (u 3) (u 4) (u 5) (u 6) (u 0) z →
      fixedExtract V (u 2) (u 3) (u 4) (u 5) (u 6) (u 0) (u 1))
    (by unfold fixedExtract fixedProjection; sets16410)
  change V.Rel K B D (fun i y => ∀ z, fixedExtract V K f g r s i z →
    fixedExtract V K f g r s i y) at t
  obtain ⟨p,m,u⟩ := select t (by
    intro i _
    by_cases r' : ∃ y, fixedExtract V K f g r s i y
    · obtain ⟨y,w⟩ := r'
      exact ⟨y,(V.adjoin_iff _ _ _).mpr (.inl w.bound),fun _ _ => w⟩
    exact ⟨V.empty,(V.adjoin_iff _ _ _).mpr (.inr rfl),fun _ w => (r' ⟨_,w⟩).elim⟩)
  refine ⟨B,b,p,rank_map_mem h v k b m,m,?_⟩
  intro i y p' z _ w
  rw [← map_at m p']
  exact u _ (pair_domain m p').1 _ w

theorem fixedChoice.move {g r s : V.obj} (h : fixedChoice V X K f g r s p)
    (e : Elementary V X Y j) (a : V.isTrans X) (b : V.isTrans Y)
    (k : V.mem K X) (fx : V.mem f X) (gx : V.mem g X)
    (rx : V.mem r X) (sx : V.mem s X) (px : V.mem p X) :
    fixedChoice V Y (V.app j K) (V.app j f) (V.app j g) (V.app j r) (V.app j s) (V.app j p) := by
  let z := push K (push f (push g (push r (push s (fun _ => p)))))
  have ok : ∀ i, V.mem (z i) X := by
    rintro (_|_|_|_|_|i)
    · exact k
    · exact fx
    · exact gx
    · exact rx
    · exact sx
    exact px
  exact ((fixedChoice.ticket V 0 1 2 3 4 5).move (s:=z) e a b 6 k (fun i _ => ok i)).mp h

end IU13B2.Dyadic.InternalTree.Loom
