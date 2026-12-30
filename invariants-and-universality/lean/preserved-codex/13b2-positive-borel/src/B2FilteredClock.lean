import B2FilteredChild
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

theorem tagPolicy.nextChoice
    (z : tagPolicy G a₀ d c X ξ τ W A₀ j K L xx rules PP II JJ)
    (filter₀ : secondFilter a₀.ext rules PP (a₀.emb.j (V.app a₀.H δ)) yy RR)
    (imap : a₀.ext.Map II a₀.ext.omega a₀.ext.omega)
    (choose : ∀ i, a₀.ext.mem i a₀.ext.omega →
      LeastLegal a₀.ext RR a₀.F (a₀.ext.app PP i) (a₀.ext.app II i))
    (u : a₀.ext.mem nn a₀.ext.omega) :
    let m := a₀.ext.app a₀.F (a₀.ext.app II (a₀.ext.succ nn))
    a₀.ext.mem (a₀.ext.app (a₀.emb.j d) (a₀.ext.app a₀.F (a₀.ext.app II nn)))
      (a₀.ext.app (a₀.emb.j d) m) ∧
    (rootOffer G a₀ d c X τ W A₀ j K m ∨
      retainedOffer G a₀ d c X ξ τ W A₀ K L xx II JJ nn m) := by
  have n := a₀.ext.laws.infinity.1.2 _ u
  have ma := (a₀.table.1.2 _ (imap.2 _ n).1).1
  obtain ⟨_,e,h⟩ := (choose _ n).1
  rw [← map_at a₀.table.1 e] at h
  exact (z.later _ _ u ma).mp ((filter₀ _ _ n ma).mp h).1

theorem zeroBeforeTick (s : V.mem n V.omega) : V.mem V.empty (V.succ n) := by
  apply (ord_compare (ord_mem V.omega_ord V.laws.infinity.1.1)
    (ordinal_succ_native (ord_mem V.omega_ord s))).resolve_left
  exact fun h => V.laws.empty_spec _ (h _ (at_top _ _))

theorem tagPolicy.clock
    (z : tagPolicy G a₀ d c X ξ τ W A₀ j K L xx rules PP II JJ)
    (filter₀ : secondFilter a₀.ext rules PP (a₀.emb.j (V.app a₀.H δ)) yy RR)
    (imap : a₀.ext.Map II a₀.ext.omega a₀.ext.omega)
    (choose : ∀ i, a₀.ext.mem i a₀.ext.omega →
      LeastLegal a₀.ext RR a₀.F (a₀.ext.app PP i) (a₀.ext.app II i))
    (u : a₀.ext.mem nn a₀.ext.omega) :
    ∀ κ p n v N, moveTag a₀.ext (a₀.ext.app a₀.F (a₀.ext.app II nn)) κ p n v N →
      a₀.ext.mem n (a₀.ext.succ nn) := by
  intro κ p n v N h
  have root (r : rootOffer G a₀ d c X τ W A₀ j K (a₀.ext.app a₀.F (a₀.ext.app II nn))) :
      a₀.ext.mem n (a₀.ext.succ nn) := by
    obtain ⟨k,t,q,e,_,_⟩ := r
    rw [e] at h
    have tag := (moveTag.lift (κ := k) (p := q) (n := V.empty) (v := V.empty) (N := t) a₀.emb).mpr rfl
    rw [(h.inj tag).2.2.1,a₀.emb.zero]
    exact zeroBeforeTick u
  rcases internalTime u with rfl|⟨i,w,rfl⟩
  · exact root z.start
  rcases (z.nextChoice filter₀ imap choose w).2 with x|x
  · exact root x
  obtain ⟨q,b',_,v',_,_,_,k,_,t,_,_,_,_,_,g,_,_,_,_,_,_,_,_,_,e,_⟩ := x
  rw [e] at h
  have tag := (moveTag.lift (κ := k) (p := q) (n := V.succ b') (v := v') (N := t) a₀.emb).mpr rfl
  rw [(h.inj tag).2.2.1,a₀.emb.succ]
  have ord := ord_mem a₀.ext.omega_ord u
  apply (ord_compare (ordinal_succ_native (ord_mem ord g)) (ordinal_succ_native ord)).resolve_left
  intro y
  exact not_self (((a₀.ext.mem_succ _ _).mp (y _ (at_top _ _))).elim (fun r => ord.1 _ g _ r)
    (fun e => e ▸ g))


end IU13B2.Dyadic.InternalTree.Loom
