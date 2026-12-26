import IU841Identification
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y r : M}


open IU842 (allY)
variable {f g s X L m a : M}

open Data (layer)
variable {h : d.Inputs K} {n : NatI h.zf} {u v : NatI h.zf → Money h.zf}

open IU842 (mass)
variable {T A B : M}
variable {P p t U V W J R : M}
variable {F : M}
open IU844 (Maps App Graph)
variable {i j k b Z D : M}

variable {S e : M}

theorem discrepancyCeiling (h : d.Inputs K) (hl : d.fair L)
    (ls : d.largest K S) (sm : ap S d.Y m) (sum : d.plus m e d.I)
    (ev : d.event J) : ∃ v, d.gap L K J v ∧ le v e := by
  obtain ⟨x,kx⟩ := rows h hl _ h.prior.1 _ ev
  obtain ⟨y,ky⟩ := cols h hl _ h.prior.1 _ ev
  obtain ⟨a,sa⟩ := rows h hl _ ls.1.1 _ ev
  obtain ⟨b,sb⟩ := cols h hl _ ls.1.1 _ ev
  have eq := sublawExchange h hl ls.1 (fun _ sv => ls.2.1 _ _ _ sv h.prior.2) ev sa sb
  subst b
  have num := numeric h
  obtain ⟨v,dist⟩ := num.distance _ _ (Data.integralNum kx) (Data.integralNum ky)
  exact ⟨v,⟨x,y,kx,ky,dist⟩,num.box _ _ _ _ _
    (rowInterval h hl _ _ ls.1.1 h.prior ls.2.1 _ _ sm sum _ ev _ _ sa kx)
    (colInterval h L _ _ ls.1.1 h.prior ls.2.1 _ _ sm sum _ ev _ _ sb ky) dist⟩

theorem restrictionExtrema (h : d.Inputs K) (hl : d.fair L)
    (common : d.AB L K T D Z) (finite : d.finite S) (sk : below S K)
    (off : Data.restrictOff K S D) (no : d.noHit L S)
    (sm : ap S d.Y m) (ke : ap K D e) (sum : d.plus m e d.I)
    (best : d.Optimal L K T e) : d.result L T D Z K := by
  have ls := identifyRestriction h hl common finite sk off no
  have quota := Data.capacityAttained h (regularity h) ls sm
  have tv := sharpTV h hl common ke ls sm sum
  obtain ⟨J,ev,hit,row⟩ := h.eventIntegral _ _ _ _ best.2.1
  have zero := hitColumn h hl h.prior.1 best.1 ev hit
  have gap : d.gap L K J e := ⟨e,d.O,row,zero,.inr (plusZero h sum.2.1)⟩
  exact ⟨S,m,e,ls.1,sk,ls.2.2,off,sm,sum,quota.1,quota.2,tv.1,tv.2,
    ⟨J,ev,gap⟩,fun _ hh => discrepancyCeiling h hl ls sm sum hh,
    best.2.1,best.2.2,common.2.2.2.2⟩

theorem missingMass (h : d.Inputs K) : d.conclusion K := by
  obtain ⟨L,T,D,Z,hl,common,_,transfer⟩ := commonTest h
  have all (η : M) (p : d.prob d.Y η) (ac : d.ac K η) : d.result L T D Z η := by
    obtain ⟨ab,_,S,m,e,fin,sub',off,no,sm,ke,sum,best⟩ := transfer η p ac
    exact restrictionExtrema {h with prior := p} hl ab fin sub' off no sm ke sum best
  exact ⟨L,T,D,Z,hl,common.1,common.2.1,common.2.2.1,common.2.2.2.1,
    all K h.prior (fun _ e => e),all⟩
end
end IU841.Link
