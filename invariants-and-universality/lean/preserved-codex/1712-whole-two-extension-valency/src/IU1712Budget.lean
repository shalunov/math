import IU1712Collect
/-! Internal budget changes, and the successor cut on arbitrary index sets. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2700000
noncomputable section
universe u
namespace IU1712.Join
open IUActualGroundForcing MixedBV.Ground MixedBV.Ground.Relative ZFSet
open IU1712.Code
variable {N L X Y Z D H K I E F T x y z a b : ZFSet.{u}} {m : Arrow}

variable (U : Space N) (B : FiniteFrame N)

include U in
theorem moveBudget (hl : L ∈ N) (hi : I ∈ N) (hk : K ∈ N)
    (le : Below N I K) (h : Code.RosterCovers m N omega L I) :
    Code.RosterCovers m N omega L K := by
  obtain ⟨F,hf,f,serve⟩ := h
  obtain ⟨E,he,e⟩ := le
  obtain ⟨Y,bank⟩ := U.power (U.prod hl hl)
  have hv := (two he hf).cons hi
  obtain ⟨W,hw,sub,r⟩ := cutPairs U hk bank.1 hv
    (d := fun j H => ∃ i ∈ I, pair i j ∈ E ∧ pair i H ∈ F)
    (Test.someIn U (parameter hv 0).up.up
      ((Test.edge U Slot.new Slot.new.up.up (parameter hv 1).up.up.up).and
        (Test.edge U Slot.new Slot.new.up (parameter hv 2).up.up.up)))
  refine ⟨W,hw,⟨?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨j,hj,H,hH,rfl⟩ := mem_prod.mp (sub hz)
    obtain ⟨_,_,_,_,_,ih⟩ := (r _ _).mp hz
    exact ⟨j,hj,H,U.down bank.1 hH,rfl,(family_entry f ih).2.2⟩
  · intro j _ A ha C hc ja jc
    obtain ⟨_,_,i,t,ij,ia⟩ := (r _ _).mp ja
    obtain ⟨_,_,k,_,kj,kc⟩ := (r _ _).mp jc
    exact f.2 _ t _ ha _ hc ia (e.2 _ _ _ kj ij ▸ kc)
  · intro D hd d
    obtain ⟨i,t,H,hh,ih,a⟩ := serve D hd d
    obtain ⟨j,hj,ij⟩ := maps e.1 t
    have hY := (bank.2 H).mpr ⟨hh,fun _ z => mem_prod.mpr ((family_entry f ih).2.2.1.1 _ z)⟩
    exact ⟨j,hj,H,hh,(r _ _).mpr ⟨hj,hY,i,t,ij,ih⟩,a⟩

/-- Ordinary internal cardinal existence. The bijection and its target
initial ordinal must both be elements of N. -/
def Cardinals (N : ZFSet.{u}) : Prop :=
  ∀ I ∈ N, ∃ O ∈ N, Initial N O ∧ EqualSize N I O

theorem ordinalSub (hx : OrdinalSet X) (hy : OrdinalSet Y) (le : X.rank ≤ Y.rank) : X ⊆ Y :=
  fun _ hz => ordinal_lt (hx.sub hz) hy ((rank_lt_of_mem hz).trans_le le)

include U in
theorem dichotomy (cards : Cardinals N) (hi : I ∈ N) (ht : T ∈ N) (next : Next N L T) :
    Below N I L ∨ Below N T I := by
  obtain ⟨O,ho,o,eq⟩ := cards _ hi
  rcases lt_or_ge O.rank T.rank with l|l
  · have h := ordinal_lt o.1 next.2.1.1 l
    have bound : O.rank ≤ L.rank := le_of_not_gt fun bad =>
      next.2.2 O h ⟨ordinal_lt (next.2.1.1.sub next.1) o.1 bad,o⟩
    obtain ⟨F,hf,f,_⟩ := eq
    exact .inl (chain U hi ho (U.down ht next.1) ⟨_,hf,f⟩
      (subBelow (diagonal U ho) (ordinalSub o.1 (next.2.1.1.sub next.1) bound)))
  · exact .inr (chain U ht ho hi (subBelow (diagonal U ht) (ordinalSub next.2.1.1 o.1 l))
      (EqualSize.reverse U hi ho eq))

def OnePoint (T : ZFSet.{u}) : Prop := ∃ x ∈ T, ∀ y ∈ T, y = x

include B in
theorem tiny (one : OnePoint T) (ht : T ∈ N) (hi : I ∈ N) (yes : Nonvoid I) :
    Below N T I := by
  obtain ⟨t,ht',u⟩ := one
  obtain ⟨i,hi',_⟩ := yes
  have put := B.add (B.pairs (B.down ht ht') (B.down hi hi')) B.empty
  have read {z : ZFSet.{u}} (h : z ∈ insert (pair t i) (∅ : ZFSet)) : z = pair t i :=
    (mem_insert_iff.mp h).resolve_right (notMem_empty _)
  refine ⟨_,put,⟨?_,?_⟩,?_⟩
  · intro z hz
    rw [read hz]
    exact pair_mem_prod.mpr ⟨ht',hi'⟩
  · intro x hx
    rw [u _ hx]
    exact ⟨i,mem_insert _ _,fun _ h => (pair_inj.mp (read h)).2⟩
  · exact fun _ _ _ p q => (pair_inj.mp (read p)).1.trans (pair_inj.mp (read q)).1.symm

include B in
theorem occupied (h : Code.RosterCovers m N omega L I) : Nonvoid I := by
  obtain ⟨_,_,_,serve⟩ := h
  obtain ⟨i,hi,_⟩ := serve _ B.empty (emptyAll B m L)
  exact ⟨i,hi,rfl⟩

/- The whole family spectrum is determined by one positive budget
and, for the successor case, just one negative budget. -/
include U B in
theorem cutSpectrum (hl : L ∈ N) (ht : T ∈ N)
    (high : Code.RosterCovers m N omega L T)
    (low : OnePoint T ∨ (Cardinals N ∧ Next N L T ∧ ¬ Code.RosterCovers m N omega L L))
    (hi : I ∈ N) : Code.RosterCovers m N omega L I ↔ Below N T I := by
  refine ⟨?_,fun e => moveBudget U hl ht hi e high⟩
  intro h
  rcases low with one|⟨cards,next,bad⟩
  · exact tiny B one ht hi (occupied B h)
  · exact (dichotomy U cards hi ht next).resolve_left (fun e => bad (moveBudget U hl hi hl e h))

include U B in
theorem minimum (hl : L ∈ N) (ht : T ∈ N) (bank : Pow N (prod L L) K) (list : Listed N K)
    (spectrum : ∀ I ∈ N, Code.RosterCovers m N omega L I ↔ Below N T I) :
    Relative.Minimum N (kind m) L T := by
  have h := (spectrum T ht).mpr (subBelow (diagonal U ht) (fun _ h => h))
  obtain ⟨F,hf,f⟩ := toPublic U B hl ht h
  exact ⟨⟨T,ht,F,hf,diagonal U ht,f⟩,fun _ hi _ hg g =>
    (spectrum _ hi).mp (toRoster U B hl hi bank list ⟨_,hg,g⟩)⟩

end IU1712.Join
end
