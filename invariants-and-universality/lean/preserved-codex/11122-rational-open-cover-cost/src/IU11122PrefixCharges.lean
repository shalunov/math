import IU11122OpenDecoder
import IU11121PartialSums

set_option maxHeartbeats 12000000
set_option maxRecDepth 4200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j x b μ d S c F ν e t y u v w z p q r s l i n : V.obj}
variable {A B C U K L R H Q E G T X : V.obj}

/-- IU11121PartialSums' clocked accumulation using only the actual
probability graph and the cuts of its measurable events. -/
theorem probability_totals (pr : Probability V.toSets S c ν) (mE : V.Map E V.omega c) :
    ∃ s, Totals V ν E s := by
  obtain ⟨T,cuts⟩ := all_cuts V
  obtain ⟨U,prod⟩ := V.cartesian V.omega T
  obtain ⟨_,mν⟩ := pr.2.1
  obtain ⟨R,hR⟩ := V.relate U T (push ν (V.env E))
    (fun z => Accumulate V (z 2) (z 3) (z 0) (z 1)) (dAcc V 5 6 0 1)
  obtain ⟨f,mf,sel⟩ := select hR (by
    intro i hi
    obtain ⟨n,w,mn,mw,eq⟩ := (prod i).mp hi
    have row := mE.2 n mn
    obtain ⟨t,ct,ad⟩ := add_exists ((cuts w).mp mw) (pr.2.2.1 _ row.1)
    exact ⟨t,(cuts _).mpr ct,n,w,_,_,eq,row.2,(mν.2 _ row.1).2,ad⟩)
  obtain ⟨s,ms,start,step⟩ := indexed_step (V := V) prod mf ((cuts _).mpr (zero_cut V))
  refine ⟨s,⟨T,ms⟩,start,?_⟩
  intro n mn
  have mw := (ms.2 _ mn).1
  refine ⟨(cuts _).mp mw,?_⟩
  have rule : Accumulate V ν E (V.ordered n (V.app s n)) (V.app f (V.ordered n (V.app s n))) :=
    sel _ ((prod _).mpr ⟨n,_,mn,mw,rfl⟩)
  obtain ⟨i,v,a,y,eq,ea,ny,ad⟩ := rule
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
  rw [step _ mn,map_at mE ea,map_at mν ny]
  exact ad

theorem charge_add_unique (cu : Cut V.toSets u) (cv : Cut V.toSets v)
    (cw : Cut V.toSets w) (cz : Cut V.toSets z)
    (a : Add V.toSets u v w) (b' : Add V.toSets u v z) : w = z :=
  sub_eq (V := V)
    (add_mono cu cv cw cu cv cz a b' (fun _ h => h) (fun _ h => h))
    (add_mono cu cv cz cu cv cw b' a (fun _ h => h) (fun _ h => h))

/-- Every valid total is the same internal graph, including at every
possibly nonstandard index. -/
theorem probability_totals_unique (pr : Probability V.toSets S c ν) (mE : V.Map E V.omega c)
    (hs : Totals V ν E s) (ht : Totals V ν E t) : s = t := by
  obtain ⟨T,cuts⟩ := all_cuts V
  have toT (u) (hu : Totals V ν E u) : V.Map u V.omega T := by
    obtain ⟨_,m⟩ := hu.1
    exact ⟨m.1,fun n mn => ⟨(cuts _).mpr (hu.2.2 n mn).1,(m.2 _ mn).2⟩⟩
  have ms := toT s hs
  have mt := toT t ht
  have ind := V.induct (push s (V.env t)) (fun z =>
    ∃ a, V.atPair (z 1) (z 0) a ∧ V.atPair (z 2) (z 0) a) (by int16410)
  have both : ∀ n, V.mem n V.omega → ∃ a, V.atPair s n a ∧ V.atPair t n a := by
    apply ind
    · have h := (mt.2 _ V.laws.infinity.1.1).2
      rw [ht.2.1.trans hs.2.1.symm] at h
      exact ⟨_,(ms.2 _ V.laws.infinity.1.1).2,h⟩
    intro n mn ih
    obtain ⟨a,sa,ta⟩ := ih
    have eq : V.app s n = V.app t n := (map_at ms sa).trans (map_at mt ta).symm
    have sn := V.laws.infinity.1.2 _ mn
    obtain ⟨cs,ad⟩ := hs.2.2 n mn
    rw [eq] at ad cs
    have next := charge_add_unique cs (pr.2.2.1 _ (mE.2 _ mn).1)
      (hs.2.2 _ sn).1 (ht.2.2 _ sn).1 ad (ht.2.2 _ mn).2
    have h := (mt.2 _ sn).2
    rw [← next] at h
    exact ⟨_,(ms.2 _ sn).2,h⟩
  apply V.map_ext ms mt
  intro n mn
  obtain ⟨_,sa,ta⟩ := both n mn
  exact (map_at ms sa).trans (map_at mt ta).symm

end
end IU11122
