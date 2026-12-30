import B2WideRun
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


open Fragment
variable {S₁ C g₀ : V.obj}
theorem wideRows.join (q : V.InfiniteCard k) (w : wideRows V H f A g₀ k) :
    ∃ U, V.sub A U ∧ V.sub U H ∧ V.AtMost U k ∧ Fragment.Closed V H f U := by
  obtain ⟨_,m⟩ := w.rows
  obtain ⟨r,t⟩ := V.relate V.omega H (V.env g₀)
    (fun e => ∃ a, V.atPair (e 2) (e 0) a ∧ V.mem (e 1) a) (by int16410)
  obtain ⟨U,d⟩ := V.cut H (push V.omega (V.env r))
    (fun e => ∃ i, V.mem i (e 1) ∧ V.atPair (e 2) i (e 0)) (by int16410)
  change ∀ z, V.mem z U ↔ V.mem z H ∧ ∃ i, V.mem i V.omega ∧ V.atPair r i z at d
  change V.Rel V.omega H r (fun i z => ∃ a, V.atPair g₀ i a ∧ V.mem z a) at t
  have row (i) (hi : V.mem i V.omega) (z) (hz : V.mem z H) :
      V.atPair r i z ↔ V.mem z (V.app g₀ i) :=
    (t.2 _ _ hi hz).trans ⟨fun ⟨_,h,k⟩ => (map_at m h).symm ▸ k,fun h => ⟨_,(m.2 _ hi).2,h⟩⟩
  have inside (i) (hi : V.mem i V.omega) : V.sub (V.app g₀ i) U := by
    intro z hz
    have b := w.inside i hi z hz
    exact (d _).mpr ⟨b,i,hi,(row _ hi _ b).mpr hz⟩
  refine ⟨U,w.start ▸ inside _ V.laws.infinity.1.1,fun _ b => ((d _).mp b).1,?_,
    fun _ b => b,?_⟩
  · refine cover_bound (r := r) q (sub_bound (infinite_sub q))
      (fun _ hz => ((d _).mp hz).2) ?_
    intro i hi B l
    exact ZFCModel.trans (sub_bound (fun z hz => (row i hi z ((d _).mp ((l _).mp hz).1).1).mp
      ((l _).mp hz).2)) (w.small _ hi)
  · intro x y z hx hy hz b
    obtain ⟨u,i,hi,t⟩ := (d _).mp hx
    obtain ⟨v,j,hj,l⟩ := (d _).mp hy
    have ix := (row _ hi _ u).mp t
    have jy := (row _ hj _ v).mp l
    have step (n) (hn : V.mem n V.omega) (p : V.mem x (V.app g₀ n)) (q : V.mem y (V.app g₀ n)) :=
      inside _ (V.laws.infinity.1.2 _ hn) z ((w.next n hn).2 _ _ _ p q hz b)
    rcases V.omega_ord.2.2 _ _ hi hj with e|e|e
    · subst j
      exact step _ hi ix jy
    · exact step _ hj (w.increasing hi hj e _ ix) jy
    exact step _ hi ix (w.increasing hj hi e _ jy)

theorem wideClosure (q : V.InfiniteCard k) (h : Rule V H f) (sub : V.sub A H) (c : V.AtMost A k) :
    ∃ U, V.sub A U ∧ V.sub U H ∧ V.AtMost U k ∧ Fragment.Closed V H f U := by
  obtain ⟨_,w⟩ := wideSequence q h sub c
  exact w.join q



end IU13B2.Dyadic.InternalTree.Loom
