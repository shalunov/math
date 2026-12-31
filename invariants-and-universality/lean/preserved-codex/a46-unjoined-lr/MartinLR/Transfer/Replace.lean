import MartinLR.Transfer.Ledger

/-! Swap the addressed finite part of one lane. No bits outside
the exchanged prefix, even in the same lane, may change. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Rounding
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

open Counting RR.Internal.Cubical RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift (full_pair lane_agree)
open FirstJump.Minima.Internal
namespace Affine
variable {n j m d w l : N M} {a b y z : Real M}
  {I J : Γ → N M} {X Y : Γ → Real M}

def field (j n t : N M) := lo t = j ∧ hi t < n
def Outside (j n m : N M) (x y : Real M) :=
  ∀ t, t < m → ¬field j n t → bit x t = bit y t

theorem fieldD (j n : N M) (i : Num A I) : D A (fun z => field j n (I z)) :=
  (i.lo.eq (Num.const _)).and (i.hi.lt (Num.const _))
theorem outsideD (j n m : N M) (x : RV A X) (y : RV A Y) :
    D A (fun z => Outside j n m (X z) (Y z)) := by
  apply D.allN
  let t := Num.norm (V.last A)
  exact (t.lt (Num.const _)).imp ((fieldD _ _ t).neg.imp
    ((bitD x.up t).eq (bitD y.up t)))

theorem replace (j n m : N M) (y : Real M) (v : l < pow n) :
    ∃ x, Outside j n m y x ∧ rank (lane j x) n = l := by
  obtain ⟨z,h⟩ := all_ticks v
  let f := fun i => if field j n i then bit z (hi i) else bit y i
  let i := Num.norm (V.root M)
  have g : Inside f :=
    graph_exists (Num.cond (fieldD _ _ i) (bitD (RV.const _) i.hi) (bitD (RV.const _) i))
  refine ⟨tape f,fun k _ u => ?_,Eq.trans (rank_agree (Y:=z) ?_) h⟩
  · rw [g.bit_tape,show f k = bit y k from ite_eq_right u,bit_bool]
  intro k u
  have p : field j n (cp j k) := ⟨lo_cp _ _,(hi_cp _ _).symm ▸ u⟩
  rw [lane_bit,g.bit_tape,show f (cp j k) = bit z (hi (cp j k)) from ite_eq_left p,hi_cp,bit_bool]

theorem complete (v : Outside j n m a b) (h : Agree a y m) (g : Outside j n m y z)
    (f : rank (lane j b) n = rank (lane j z) n) : Agree b z m := by
  intro i e
  by_cases p : field j n i
  · have t := rank_eq_agree f _ p.2
    rw [lane_bit,lane_bit,←p.1,full_pair] at t
    exact t
  exact (v _ e p).symm.trans ((h i e).trans (g _ e p))

def Route (j n m d w p q : N M) :=
  ∃ a b : Real M, p = cp (lo p) (Cyl a m) ∧ q = cp (lo q) (Cyl b m) ∧
    lo p < d ∧ lo q < d+1 ∧ Outside j n m a b ∧
    Account d w (rank (lane j a) n) (lo p) (rank (lane j b) n) (lo q)

theorem routeD (j n m d w : N M) : SeqDef M (Route j n m d w) := by
  intro Γ A I J u v
  apply D.exR
  apply D.exR
  let p := u.up.up
  let q := v.up.up
  let a := (RV.view (V.last A)).up
  let b := RV.view (V.last A.up)
  have y := rankD (laneD (Num.const j) a) (Num.const n)
  have x := rankD (laneD (Num.const j) b) (Num.const n)
  exact (p.eq (p.lo.cp (cylD a (Num.const _)))).and
    ((q.eq (q.lo.cp (cylD b (Num.const _)))).and ((p.lo.lt (Num.const _)).and
    ((q.lo.lt (Num.const _)).and ((outsideD _ _ _ a b).and
      ((((RR.Internal.Rounding.timesD (Num.const d) y).add (Num.const w)).add p.lo).eq
        ((RR.Internal.Rounding.timesD (Num.const (d+1)) x).add q.lo))))))

theorem route_unique {p q r : N M} (v : cp j n ≤ m)
    (e : Route j n m d w p q) (f : Route j n m d w p r) : q = r := by
  obtain ⟨a,b,g,t,_,l,x,h⟩ := e
  obtain ⟨y,z,k,u,_,s,o,p'⟩ := f
  have a' : Agree a y m := agreeCyl
    (by rw [(cp_inj (g.symm.trans k)).2];exact own _ _)
  rw [rank_agree (lane_agree _ v a')] at h
  obtain ⟨i,c⟩ := account_unique l s h p'
  exact t.trans ((show cp (lo q) (Cyl b m) = cp (lo r) (Cyl z m) by
    rw [c,cyl_eq (complete x a' o i)]).trans u.symm)

theorem route_inj {p q r : N M} (v : cp j n ≤ m)
    (e : Route j n m d w p r) (f : Route j n m d w q r) : p = q := by
  obtain ⟨a,b,g,t,l,_,x,h⟩ := e
  obtain ⟨y,z,k,u,s,_,o,p'⟩ := f
  have b' : Agree b z m := agreeCyl
    (by rw [(cp_inj (t.symm.trans u)).2];exact own _ _)
  rw [rank_agree (lane_agree _ v b')] at h
  obtain ⟨i,c⟩ := account_inj l s h p'
  have b'' : Agree a y m := complete (j:=j) (n:=n) (fun _ l t => (x _ l t).symm) b'
    (fun _ l t => (o _ l t).symm) i
  exact g.trans ((show cp (lo p) (Cyl a m) = cp (lo q) (Cyl y m) by
    rw [c,cyl_eq b'']).trans k.symm)

theorem one_lane {P Q : Real M → Prop} (v : cp j n ≤ m) (b : w < pow n)
    (p : Region M P) (q : Region M Q)
    (f : ∀ y, Q y → ∀ x, Outside j n m y x →
      Bracket d w (rank (lane j x) n) (rank (lane j y) n) → P x) :
    d*size Q m ≤ (d+1)*size P m := by
  let R := Route j n m d w
  let F := fun i => pick 0 (R i)
  have u : Inside F := by
    apply graph_exists
    apply Num.pick
    exact routeD _ _ _ _ _ (Num.norm (V.root M)).up (Num.norm (V.last _))
  let A' := pile d (fun _ => slice Q m)
  let B' := pile (d+1) (fun _ => slice P m)
  have src : Card A' (d*size Q m) := by
    rw [←mul_eq,RR.Internal.Rounding.times_comm]
    exact copies_card (slice_local q _) (size_card q _) d
  have dst : Card B' ((d+1)*size P m) := by
    rw [←mul_eq,RR.Internal.Rounding.times_comm]
    exact copies_card (slice_local p _) (size_card p _) _
  have ok (i) (l : A' i) : R i (F i) ∧ B' (F i) := by
    obtain ⟨t,_,a,⟨y,rfl,h⟩,rfl⟩ := l
    obtain ⟨z,r,e,g,c⟩ := account_exists a (rank_bound (lane j y) n) b
    obtain ⟨x,t',w'⟩ := replace j n m y e
    rw [←w'] at c
    have s : R (cp t (Cyl y m)) (cp r (Cyl x m)) :=
      ⟨y,x,by simp only [lo_cp],by simp only [lo_cp],
        by rwa [lo_cp],by rwa [lo_cp],t',by rwa [lo_cp,lo_cp]⟩
    have l : F (cp t (Cyl y m)) = cp r (Cyl x m) :=
      pick_spec s (fun _ p' => route_unique v p' s)
    rw [l]
    exact ⟨s,r,_,g,⟨x,rfl,f y h x t' (account_bracket a g c)⟩,rfl⟩
  apply src.le dst u (fun i l => (ok i l).2)
  intro i r l h z
  have e := (ok _ l).1
  rw [z] at e
  exact route_inj v e (ok _ h).1

end Affine
end MartinLR.Transfer
