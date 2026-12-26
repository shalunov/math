import IU4102FreshAnchor
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def AnchoredIndex (z B n : V) (marked : Bool) : Prop :=
  marked = true ∧ (n = z ∨ ∃ m, m ∈ B ∧ succ m n)

def anchoredIndexF (z B n : Nat) (marked : Bool) : F :=
  if marked then alt (.eq n z) (ex (both (.mem 0 (B+1)) (succF 0 (n+1)))) else .bot

theorem anchoredIndexS (s : Nat → V) (z B n : Nat) (marked : Bool) :
    sat (anchoredIndexF z B n marked) s ↔ AnchoredIndex (s z) (s B) (s n) marked := by
  cases marked <;> simp [anchoredIndexF,AnchoredIndex,orS,exS,andS,sat,succS,push]

def AnchorMask (w z J B U : V) (marked : Bool) : Prop :=
  ∀ k, k ∈ U ↔ k ∈ w ∧ ∃ n, val J n k ∧ AnchoredIndex z B n marked

theorem actualAnchorMask (H : ZF V) (w z J B : V) (marked : Bool) :
    ∃ U, AnchorMask w z J B U marked := by
  exact sep H w (fun k => ∃ n, val J n k ∧ AnchoredIndex z B n marked)
    (ex (both (valF 3 0 1) (anchoredIndexF 2 4 0 marked)))
    (push z (push J fun _ => B)) (by intros; simp only [exS,andS,valS,anchoredIndexS,push])

/-- On the distinct predecessor enumeration the selected code
classes read exactly the chosen natural slots, not arbitrary
physical positions of repeated values. -/
theorem anchorMaskMatch {w z C E r f J B T U V' : V} {left right : Bool}
    (gf : RankedRoster w C r f) (d : DistinctRosterSlots w E r f J)
    (mu : AnchorMask w z J B U left) (mv : AnchorMask w z J T V' right) :
    SelectedMatch E r U V' f f ↔
      ∀ n, n ∈ w → AnchoredIndex z B n left → AnchoredIndex z T n right := by
  constructor
  · intro m n nw hn
    obtain ⟨k,nk⟩ := total d.1 nw
    obtain ⟨x,kx⟩ := total gf (typed d.1 nk).2
    obtain ⟨l,y,lV,ly,xy⟩ := m k x ((mu k).mpr ⟨(typed d.1 nk).2,n,nk,hn⟩) kx
    obtain ⟨_,j,jl,hj⟩ := (mv l).mp lV
    have e := (d.2 n j k l x y nk jl kx ly).mp xy
    exact e.symm ▸ hj
  · intro m k x ku kx
    obtain ⟨kw,n,nk,hn⟩ := (mu k).mp ku
    exact ⟨k,x,(mv k).mpr ⟨kw,n,nk,m n (typed d.1 nk).1 hn⟩,kx,
      (d.2 n n k k x x nk nk kx kx).mpr rfl⟩

/-- The first-free successor real code uses a reserved zero marker
and a private successor slot for each input bit. This proves both
the correct orientation of containment and separation from the
empty default on the original distinct predecessor values. -/
theorem anchoredTrueMaskInclusion (H : ZF V) {w z C E r f J B T U V' : V}
    (hw : omega w) (zz : void z) (gf : RankedRoster w C r f) (d : DistinctRosterSlots w E r f J)
    (bw : sub B w) (mu : AnchorMask w z J B U true) (mv : AnchorMask w z J T V' true) :
    SelectedMatch E r U V' f f ↔ sub B T := by
  refine (anchorMaskMatch gf d mu mv).trans ⟨?_,?_⟩
  · intro h n nb
    obtain ⟨k,kw,s⟩ := hw.1.2 n (bw n nb)
    rcases (h k kw ⟨rfl,.inr ⟨n,nb,s⟩⟩).2 with e|⟨j,jt,s'⟩
    · exact (zz n (e ▸ succMem s)).elim
    · exact (succUniq H s' s) ▸ jt
  · intro h n _ hn
    exact ⟨rfl,hn.2.elim .inl (fun ⟨k,kb,s⟩ => .inr ⟨k,h k kb,s⟩)⟩

theorem anchoredMarkerNotDefault {w z C E r f J B T U V' : V}
    (zw : z ∈ w) (gf : RankedRoster w C r f) (d : DistinctRosterSlots w E r f J)
    (mu : AnchorMask w z J B U true) (mv : AnchorMask w z J T V' false) :
    ¬ SelectedMatch E r U V' f f := by
  intro h
  exact Bool.noConfusion (((anchorMaskMatch gf d mu mv).mp h) z zw ⟨rfl,.inl rfl⟩).1

end IU4102.Native
