import SharpMarkedReflectStep
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

def sharpReflectIncreasing (V : ZFCModel.{0}) (F i : V.obj) : Prop :=
  ∀ x, V.atPair F i x → V.Ordinal x ∧ ∀ j y, V.mem j i → V.atPair F j y → V.mem y x

theorem sharp_reflect_increasing_def (V : ZFCModel.{0}) (F i : Nat) :
    V.D (fun s => sharpReflectIncreasing V (s F) (s i)) := by
  unfold sharpReflectIncreasing
  apply D.every
  apply D.imp (D.atPair V (F+1) (i+1) 0)
  apply D.both (dRankOrdinal V 0)
  apply D.every
  apply D.every
  exact (D.atom V 1 (i+3)).imp ((D.atPair V (F+3) 1 0).imp (D.atom V 0 2))

theorem sharp_reflect_finite_increasing {fs : List Formula} {p seed F : V.obj}
    (hist : relativeHistory V (sharpReflectStep V fs V.omega p seed) V.omega F) :
    ∀ i, V.mem i V.omega → sharpReflectIncreasing V F i := by
  obtain ⟨_,_,rfl,m,rule⟩ := hist
  obtain ⟨B,rb⟩ := V.cut V.omega (V.env F)
    (fun s => ¬ sharpReflectIncreasing V (s 1) (s 0)) ((sharp_reflect_increasing_def V 1 0).neg)
  change ∀ i, V.mem i B ↔ V.mem i V.omega ∧ ¬ sharpReflectIncreasing V F i at rb
  intro i hi
  by_contra no
  obtain ⟨n,nB,min⟩ := V.laws.foundation B (nonempty_set ((rb _).mpr ⟨hi,no⟩))
  obtain ⟨nO,fail⟩ := (rb _).mp nB
  apply fail
  intro x ex
  have k := rule _ _ ex
  rcases V.pred n nO with rfl|⟨j,jO,rfl⟩
  · have h : ¬∃ j, V.mem j V.empty ∧ V.empty = V.succ j :=
      fun ⟨j,e,_⟩ => V.laws.empty_spec j e
    have child := k.2 h
    have eq : x = V.empty := V.laws.ext _ _ fun y => by
      constructor
      · intro hx
        obtain ⟨j,_,hj,_,_⟩ := (child y).mp hx
        exact (V.laws.empty_spec j hj).elim
      · intro hx
        exact (V.laws.empty_spec y hx).elim
    subst x
    exact ⟨⟨fun x h => (V.laws.empty_spec _ h).elim,
      fun x h => (V.laws.empty_spec _ h).elim,fun x _ h => (V.laws.empty_spec _ h).elim⟩,
      fun j _ h => (V.laws.empty_spec j h).elim⟩
  · have jN := (V.mem_succ j j).mpr (.inr rfl)
    have jgood : sharpReflectIncreasing V F j :=
      Classical.byContradiction fun h => min _ jN ((rb _).mpr ⟨jO,h⟩)
    have prev := (m.2 j ((V.mem_succ _ _).mpr (.inl jO))).2
    have gio := jgood _ prev
    have rr := k.1 _ _ jN rfl prev
    rcases rr with ⟨_,cand,_⟩|⟨bad,_⟩
    · refine ⟨cand.1,fun l y lN ey => ?_⟩
      rcases (V.mem_succ _ _).mp lN with e|rfl
      · exact cand.1.1 _ cand.2.1 _ (gio.2 _ _ e ey)
      · exact (map_at m ey) ▸ cand.2.1
    · exact (bad gio.1).elim

theorem sharp_reflect_omega_limit {fs : List Formula} {p seed F : V.obj}
    (hist : relativeHistory V (sharpReflectStep V fs V.omega p seed) V.omega F) :
    ∃ γ, V.Ordinal γ ∧ V.atPair F V.omega γ ∧ V.mem seed γ ∧
      (∀ x, V.mem x γ ↔ ∃ i y, V.mem i V.omega ∧ V.atPair F i y ∧ V.mem x y) ∧
      (∀ i y, V.mem i V.omega → V.atPair F i y → V.mem y γ) ∧
      (¬∃ β, V.mem β γ ∧ γ = V.succ β) := by
  have good := sharp_reflect_finite_increasing hist
  obtain ⟨_,_,rfl,m,rule⟩ := hist
  let γ := V.app F V.omega
  have e := (m.2 V.omega ((V.mem_succ _ _).mpr (.inr rfl))).2
  have ns : ¬∃ i, V.mem i V.omega ∧ V.omega = V.succ i := by
    rintro ⟨i,hi,eq⟩
    exact not_self (eq.symm ▸ V.laws.infinity.1.2 _ hi)
  have lim := (rule _ _ e).2 ns
  have o (i y : V.obj) (iO : V.mem i V.omega) (ey : V.atPair F i y) : V.Ordinal y :=
    (good i iO _ ey).1
  have og : V.Ordinal γ := by
    constructor
    · intro x xg y yx
      obtain ⟨i,a,hi,ea,xa⟩ := (lim _).mp xg
      exact (lim _).mpr ⟨i,a,hi,ea,(o _ _ hi ea).1 _ xa _ yx⟩
    constructor
    · intro x hx
      obtain ⟨i,a,hi,ea,xa⟩ := (lim _).mp hx
      exact (o _ _ hi ea).2.1 _ xa
    · intro x y xg yg
      exact sharp_ordinal_trichotomy
        (by obtain ⟨i,a,hi,ea,xa⟩ := (lim _).mp xg; exact ord_mem (o _ _ hi ea) xa)
        (by obtain ⟨i,a,hi,ea,ya⟩ := (lim _).mp yg; exact ord_mem (o _ _ hi ea) ya)
  have below (i y : V.obj) (hi : V.mem i V.omega) (ey : V.atPair F i y) : V.mem y γ := by
    have h' := V.laws.infinity.1.2 _ hi
    have ev := (m.2 (V.succ i) ((V.mem_succ _ _).mpr (.inl h'))).2
    have yv := (good _ h' _ ev).2 _ _ ((V.mem_succ _ _).mpr (.inr rfl)) ey
    exact (lim _).mpr ⟨_,_,h',ev,yv⟩
  have zero := V.laws.infinity.1.1
  have one := V.laws.infinity.1.2 _ zero
  have ez := (m.2 V.empty ((V.mem_succ _ _).mpr (.inl zero))).2
  have eo := (m.2 (V.succ V.empty) ((V.mem_succ _ _).mpr (.inl one))).2
  have seed1 := (rule _ _ eo).1 _ _ ((V.mem_succ _ _).mpr (.inr rfl)) rfl ez
  have seedγ : V.mem seed γ := by
    rcases seed1 with ⟨_,cand,_⟩|⟨bad,_⟩
    · exact (lim _).mpr ⟨_,_,one,eo,cand.2.2.1⟩
    · exact (bad (good _ zero _ ez).1).elim
  refine ⟨γ,og,e,seedγ,lim,below,?_⟩
  rintro ⟨b,bγ,eq⟩
  obtain ⟨i,y,iO,ey,by'⟩ := (lim _).mp bγ
  have yγ := below _ _ iO ey
  rcases (V.mem_succ _ _).mp (eq ▸ yγ) with yb|rfl
  · exact not_self ((o _ _ iO ey).1 _ by' _ yb)
  · exact not_self by'

end IU13B2.Dyadic.InternalTree.Loom
