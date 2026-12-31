import MartinLR.Transfer.CallCode

/-! The apparent unbounded stack search and the occupancy checks
are bounded computations in the actual model. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy
namespace Visits
variable {K X w U Z X₀ Y A₀ Z₀ : Real M} {e i j z k t x v r : N M} {C : Course M} {a b f g o : Fn M}

variable (J : Journal C (join w X) e) (O : Observations Y)
variable {D D' T T' : Real M} {c m u : N M}

open Engine

variable {q l d z' : N M}

variable {β n w' : N M}

namespace Book
variable {y a' b' i' j' : N M}

open Chunks Spacing
variable {s p h u₀ : N M}

variable {I H U' B' : Γ → N M} {R' : Γ → Real M}

variable {B : Catalogue w} (v : TLe (join w X) Y) (v' : TLe A₀ Y) (y' : C.o=IU823FO.bit Y)
variable (eq : C.g = lists B.rows X)



variable {R₀ R₁ : Real M} {b₀ d₀ y₀ p₀ p₁ : N M}
variable {σ : N M} {Sig : Γ → N M}

variable {k' c' x' t' l' u' s' r' : N M}
namespace Slots
variable {K' L' R'' F' G' W' P' H' T'' N' : Fn M}
variable {L₀ : N M → Layout M}

theorem pop_lt (e : lo t=1) : popOne t<t := by
  rw [popOne,ite_eq_left e]
  have v : hi t<t := by
    have y : plus 0 (hi t)<plus (lo t) (hi t) := by
      rw [e,comm 0,comm 1]
      exact strictR _ one_pos
    have q := cp_lt y
    rw [full_pair] at q
    exact llt (cpR _ _) q
  have y (t : N M) : hi t≤t := ll (cpR _ _) (.inl (full_pair t))
  exact llt (ll (y _) (y _)) v

theorem back_bound (w : lo (back t i)=1) : i<t := by
  suffices ∀ i t : N M, lo (back t i)=1 → i<t from this _ _ w
  apply IU823FO.D.ind (r:=fun i => ∀ t, lo (back t i)=1 → i<t)
  · let i := Num.norm (V.root M)
    let t := Num.norm (V.last (base M))
    exact IU823FO.D.allN (((backD t i.up).lo.eq (Num.const _)).imp (i.up.lt t))
  · intro t p
    rw [back_zero] at p
    exact llt (zle _) (pop_lt p)
  intro i h t y
  rw [tail_back] at y
  have r := h _ y
  by_cases e : lo t=1
  · exact llt (Sle.mpr r) (pop_lt e)
  rw [popOne,ite_eq_right e] at r
  exact (lt0 _ r).elim

theorem backPC (x : Computes o a) (l : Computes o b) :
    Computes o (fun z => back (a z) (b z)) :=
  l.loop (s:=fun _ _ => popOne) x
    ((Check.eq ident.right.right.left (kon 1)).choose ident.right.right.right.right.right (kon 0))

theorem coversPC (d : Visits.Test.Geometry o L₀) (r : Computes o a) (x : Computes o b) :
    Check o (fun z => (L₀ z).Covers (a z) (b z)) := by
  let F := fun z l i => (L₀ z).Pick (a z) l i ∧
    ∃ j, j<(L₀ z).width (S l) ∧ b z=i*(L₀ z).width (S l)+j
  have v : Check o (fun z => ∃ l, l<(L₀ z).depth ∧
      ∃ i, i<(L₀ z).count (S l) ∧ F z l i) := by
    apply checkSome _ d.depth
    apply checkSome _ (d.up.count ident.right.succ)
    apply Check.both (d.up.up.pick (r.ap ident.left.left) ident.left.right ident.right)
    let m := d.up.up.width ident.left.right.succ
    apply checkSome _ m
    exact Check.eq (x.ap ident.left.left.left) (((mulPC ident.right m).ap ident.left).add ident.right)
  apply v.congr
  intro z
  exact ⟨fun ⟨l,_,i,_,p⟩ => ⟨l,i,p⟩,fun ⟨l,i,p,h⟩ => ⟨l,p.1,i,p.2.1,p,h⟩⟩

include y' in
theorem occupationPC (T : Computes C.o f) (i : Computes C.o g) :
    Check C.o (fun z => Occupation J (roll J O (sample (f z))) (g z)) := by
  let m := (blocksPC J).ap i.left
  let d := geometryPC ((nodePC J).ap i.left) i.left
  let r := rollPC J O y' T i.left
  exact (d.collision m r).neg.both (checkSome
    (coversPC d.up ((r.ap ident.left).look ident.right) (i.right.ap ident.left)) m)

include y' in
theorem processedPC (T : Computes C.o f) (i : Computes C.o g) :
    Check C.o (fun z => Processed (Occupation J (roll J O (sample (f z)))) (g z)) := by
  let B := backPC (i.ap ident.left) ident.right
  have v := ((Check.eq B.left (kon 1)).both
    (occupationPC J O y' (T.ap ident.left) B.right.left.right)).neg
  apply (checkEvery (T:=fun z j => ¬(lo (back (g z) j)=1 ∧
    Occupation J (roll J O (sample (f z))) (hi (lo (hi (back (g z) j)))))) v i).congr
  intro z
  exact ⟨fun l j p q => l j (back_bound p) ⟨p,q⟩,fun l j _ q => l j q.1 q.2⟩

end Slots
end Book
end Visits
end MartinLR.Transfer
