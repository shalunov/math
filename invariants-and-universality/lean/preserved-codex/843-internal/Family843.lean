import Divide843
open IU842
noncomputable section
namespace IU843FO
universe u
set_option maxHeartbeats 2400000
set_option maxRecDepth 4200
variable {V : Type u} [S : L.Structure V] {z w X m t B : V}

def Scaled (h : ZF z w) (X t m : V) :=
  law z w (allY X) m ∧ mass h m X ≤ 1 ∧
    ∃ (i j : NN h) (hi : 0 < i) (hj : 0 < j),
      ∀ a, sub a X → (mass h m a).divN hi = (mass h t a).divN hj

def PartCode (z w X t u m : V) :=
  (∃ v, G m X v ∧ sub v u) ∧
  ∃ i j, N w i ∧ N w j ∧ e z i ∧ e z j ∧
    ∀ a r s, G m a r → G t a s → ∃ b, portion z w i r b ∧ portion z w j s b

theorem scaled_family (h : ZF z w) (lt : law z w (allY X) t) :
    ∃ B, ∀ m, e m B ↔ Scaled h X t m := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨D,hd⟩ := h.namedLaws X
  obtain ⟨B,hb⟩ := h.sep D (PartCode z w X t (1 : Mass h).val) (by unfold PartCode; fm)
  refine ⟨B,fun m => ?_⟩
  rw [hb,hd]
  constructor
  · rintro ⟨lm,⟨v,mv,uv⟩,i,j,ni,nj,hi,hj,k⟩
    rw [← h.valMass lm mv] at uv
    let a : NN h := ⟨i,ni⟩
    let b : NN h := ⟨j,nj⟩
    refine ⟨lm,uv,a,b,hi,hj,?_⟩
    intro A ax
    obtain ⟨c,p,q⟩ := k _ _ _ (h.atMass lm ax) (h.atMass lt ax)
    exact Mass.ext ((((mass h m A).portionIff (show 0 < a from hi)).mp p).symm.trans
      (((mass h t A).portionIff (show 0 < b from hj)).mp q))
  · rintro ⟨lm,bd,i,j,hi,hj,p⟩
    refine ⟨lm,⟨_,h.atMass lm (.refl _),bd⟩,i.val,j.val,i.nat,j.nat,hi,hj,?_⟩
    intro A r s ar as'
    have ax := (lm.1.typed ar).1
    rw [← h.valMass lm ar,← h.valMass lt as']
    exact ⟨_,((mass h m A).portionIff hi).mpr rfl,
      ((mass h t A).portionIff hj).mpr (congrArg Mass.val (p A ax))⟩

theorem compare_scaled {h : ZF z w} {m n : V}
    (a : Scaled h X t m) (b : Scaled h X t n) : leM m n ∨ leM n m := by
  obtain ⟨lm,_,i,j,hi,hj,p⟩ := a
  obtain ⟨ln,_,k,l,hk,hl,q⟩ := b
  rcases le_total (l*i) (j*k) with u|u
  · exact .inl ((h.massLe lm ln).mpr fun s hs =>
      rescale_le hi hj hk hl (p s hs) (q s hs) u)
  · exact .inr ((h.massLe ln lm).mpr fun s hs =>
      rescale_le hk hl hi hj (q s hs) (p s hs) u)

theorem scaled_self (h : ZF z w) (lt : law z w (allY X) t)
    (unit : mass h t X ≤ 1) : Scaled h X t t :=
  ⟨lt,unit,1,1,zero_lt_one,zero_lt_one,fun _ _ => rfl⟩

theorem scaled_sup (h : ZF z w) (lt : law z w (allY X) t) (unit : mass h t X ≤ 1)
    (hb : ∀ m, e m B ↔ Scaled h X t m) : ∃ u, lawSup z w X B u := by
  apply h.supLaws (fun m hm => ((hb m).mp hm).1) 1 (fun m hm => ((hb m).mp hm).2.1)
    ⟨_,(hb _).mpr (scaled_self h lt unit)⟩
  intro m n hm hn
  have id (v : V) (hv : e v B) : leM v v :=
    (h.massLe ((hb v).mp hv).1 ((hb v).mp hv).1).mpr (fun _ _ => le_rfl)
  rcases compare_scaled ((hb m).mp hm) ((hb n).mp hn) with u|u
  · exact ⟨n,hn,u,id n hn⟩
  · exact ⟨m,hm,id m hm,u⟩

theorem small_fee {h : ZF z w} {a : Mass h} (pos : 0 < a) :
    ∃ (d : NN h) (pd : 0 < d), (1 : Mass h).divN pd < a := by
  obtain ⟨p,hp,le⟩ := Mass.gap pos
  rw [zero_add] at le
  have pd := lt_of_le_of_lt p.d.nonneg p.d.nextGt
  exact ⟨_,pd,by rw [Mass.divOne]; exact lt_of_lt_of_le (NN.feeBelow hp) le⟩

/-- Subprobability rational multiples can be increased by a common
positive amount when their totals have a common strict upper bound. -/
theorem increase_scaled {h : ZF z w} (lt : law z w (allY X) t)
    (unit : mass h t X ≤ 1)
    {d : NN h} (pd : 0 < d) (sm : Scaled h X t m)
    (room : mass h m X + (1 : Mass h).divN pd ≤ 1) :
    ∃ p, Scaled h X t p ∧ mass h p X = mass h m X + (mass h t X).divN pd := by
  obtain ⟨lm,_,i,j,hi,hj,v⟩ := sm
  have e := mul_pos hj pd
  obtain ⟨b,pb,_⟩ := h.lawPortionExists lt pd
  obtain ⟨lb,hb⟩ := (h.lawPortionIff lt pd).mp pb
  obtain ⟨p,lp,up⟩ := h.sumLaw lm lb
  have hp := mul_pos hi pd
  refine ⟨p,⟨lp,?_,i*d+j,j*d,add_pos hp hj,e,?_⟩,?_⟩
  · rw [up _ (.refl _),hb _ (.refl _)]
    exact le_trans (add_le_add le_rfl (Mass.divMono pd unit)) room
  · intro A ax
    rw [up A ax,hb A ax]
    apply divide_join hp hj
    · have a := congrArg (fun x : Mass h => x.divN pd) (v A ax)
      rw [divide_twice,divide_twice] at a
      exact a
    · rw [divide_twice]; congr 1; exact mul_comm d j
  · rw [up _ (.refl _),hb _ (.refl _)]

end IU843FO
