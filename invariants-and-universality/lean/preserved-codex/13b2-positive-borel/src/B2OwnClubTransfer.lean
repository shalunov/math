import B2OwnClubSandwich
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


theorem shiftGraph.contains (g : shiftGraph V b b Y F)
    (r : V.mem V.empty b) : V.mem b Y := by
  have l := g.lower r
  have eq : V.app F V.empty = b := V.laws.ext _ _ fun x =>
    ⟨fun p => (l.2.2 _ p).resolve_right (fun ⟨t,d,_⟩ => V.laws.empty_spec t d),l.1 _⟩
  exact eq ▸ (g.1.2 _ r).1

theorem wideMark.high (w : wideMark V κ f B) (h : Inaccessible V κ) (u : omegaOneGood V κ)
    (m : V.Map f κ κ) (t : markTower V κ B F X) (q : goodMarkedSet V κ B X J)
    (v : V.mem j J) (r : V.mem i j)
    (l : V.omega = i ∨ V.mem V.omega i) :
    ∃ p, V.mem p j ∧ V.mem i p ∧ closesGraph V f p := by
  have o := h.1.1
  have jj := q.ordinals _ v
  have oj := ord_mem o jj
  have ik := o.1 _ jj _ r
  obtain ⟨Y,d,L,g⟩ := t.closed jj (q.cuts _ v) _ r _ r
  have ye := o.1 _ jj _ d
  have i0 := l.elim (fun e => e ▸ V.laws.infinity.1.1)
    (fun a => o.2.1 _ ik _ a _ V.laws.infinity.1.1)
  have uy := g.contains i0
  obtain ⟨y,a,yj,n⟩ := q.reflect_cofinal h.1 h.2.1 w.1 (w.limit h u m t) v d
  have yk := o.1 _ jj _ yj
  have iy : V.mem i y := by
    rcases o.2.2 _ _ ye yk with e|e|e
    · exact e ▸ uy
    · exact o.2.1 _ yk _ e _ uy
    exact (n e).elim
  rcases w.2.2.2 _ a with e|⟨_,c|⟨z,x,f',zk,c,xz,s⟩⟩
  · subst y
    rcases l with rfl|r
    · exact (not_self iy).elim
    exact (not_self (o.2.1 _ yk _ iy _ r)).elim
  · exact ⟨y,yj,iy,c⟩
  have zj := (s.below o zk yk).elim (fun e => e.symm ▸ yj) (oj.1 _ yj _)
  refine ⟨z,zj,?_,c⟩
  have a : V.sub z i → False := by
    intro d
    have zi := (V.ord_compare (ord_mem o (o.1 _ zk _ xz)) (ord_mem o ik)).resolve_left
      (fun e => not_self (e _ (d _ xz)))
    obtain ⟨Y',mem,a',_,_,e⟩ := t.total ik _ (o.1 _ zk _ xz)
    have sub := s.monotone e o yk ((t.ord a').mp mem)
      (ord_mem (ord_mem o zk) xz) d (fun _ a => a)
    have lt := e.lt g (ord_mem o ik) zi
    exact n ((V.ord_compare (ord_mem o yk) (ord_mem o ye)).resolve_left
      (fun d => not_self (sub _ (d _ lt))))
  exact (V.ord_compare (ord_mem o ik) (ord_mem o zk)).resolve_left a

end IU13B2.Dyadic.InternalTree.Loom
