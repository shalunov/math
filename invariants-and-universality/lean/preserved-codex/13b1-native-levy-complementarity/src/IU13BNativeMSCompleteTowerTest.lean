import IU13BNativeMSTowerDescending
import IU13BNativeMSTowerRankTests

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Large
variable {M : ZFCModel.{0}}

private theorem native_internal_successor_inj {a b : M.obj}
    (aw : M.mem a M.omega) (bw : M.mem b M.omega) (eq : M.succ a = M.succ b) : a = b := by
  rcases M.omega_ord.2.2 _ _ aw bw with e | ab | ba
  · exact e
  · have h : M.mem b (M.succ a) := eq.symm ▸ (M.mem_succ _ _).mpr (.inr rfl)
    exact ((M.mem_succ _ _).mp h).elim (fun ba => (model_mem_asymmetric ab ba).elim) Eq.symm
  · have h : M.mem a (M.succ b) := eq ▸ (M.mem_succ _ _).mpr (.inr rfl)
    exact ((M.mem_succ _ _).mp h).elim (fun ab => (model_mem_asymmetric ba ab).elim) id

def NativeTowerStrictTest (M : ZFCModel.{0}) (Y P H w i b : M.obj) :=
  (∃ S, M.atPair Y i S ∧ M.mem b S) ∧
  ∀ j, M.mem j w → i = M.succ j →
    ∃ p f g a u v, M.atPair P j p ∧ M.atPair H j f ∧ M.atPair H i g ∧
      M.atPair p b a ∧ M.atPair g b u ∧ M.atPair f a v ∧ M.mem u v

/-- A complete actual label tower cannot admit strict descent on
measure-one sets through its literal restriction maps. The tests
and coherent labels are single actual internal arrays. -/
theorem native_complete_tower_no_large_descent {κ Q Y V N P VP H VH α : M.obj}
    (ym : M.Map Y M.omega V) (pm : M.Map P M.omega VP) (hm : M.Map H M.omega VH)
    (stage : StageProjection M Y P) (functions : StageFunctions M α Y H)
    (fil : ∀ i, M.mem i M.omega → PowerFilter M (M.app Y i) (M.app N i))
    (sc : ∀ i D, M.mem i M.omega → M.mem D (M.app N i) → M.sub D (M.app Y i))
    (restrict : ∀ i b, M.mem i M.omega → M.mem b (M.app Y (M.succ i)) →
      M.sub (M.app (M.app P i) b) b)
    (same_domain : ∀ i a b, M.mem i M.omega → M.mem a (M.app Y i) →
      M.mem b (M.app Y i) → ∃ S, M.Map a S κ ∧ M.Map b S κ)
    (complete : CountableLabelComplete M κ Q Y N)
    (large : ∀ j, M.mem j M.omega →
      LargePred M (M.app N (M.succ j)) (fun b =>
        M.mem (M.app (M.app H (M.succ j)) b)
          (M.app (M.app H j) (M.app (M.app P j) b)))) :
    False := by
  let B := M.power (M.sUnion V)
  let env := push Y (push P (push H (M.env M.omega)))
  have spec : M.D (fun s => NativeTowerStrictTest M (s 2) (s 3) (s 4) (s 5) (s 1) (s 0)) := by
    unfold NativeTowerStrictTest
    sets16410
  obtain ⟨R,r⟩ := M.relate M.omega B env
    (fun s => ∀ a, M.mem a (s 1) ↔ NativeTowerStrictTest M (s 2) (s 3) (s 4) (s 5) (s 0) a)
    (by unfold NativeTowerStrictTest; sets16410)
  change M.Rel M.omega B R (fun i D => ∀ a, M.mem a D ↔ NativeTowerStrictTest M Y P H M.omega i a) at r
  have tRead (i : M.obj) (iw : M.mem i M.omega) (b : M.obj) :
      NativeTowerStrictTest M Y P H M.omega i b ↔ M.mem b (M.app Y i) ∧
        ∀ j, M.mem j M.omega → M.succ j = i →
          M.mem (M.app (M.app H i) b) (M.app (M.app H j) (M.app (M.app P j) b)) := by
    unfold NativeTowerStrictTest
    constructor
    · rintro ⟨⟨S,si,bs⟩,rt⟩
      have by' := (map_at ym si).symm ▸ bs
      refine ⟨by',fun j jw ji => ?_⟩
      obtain ⟨p,f,g,a,u,v,pj,fj,gi,pb,gb,fa,uv⟩ := rt _ jw ji.symm
      rw [←map_at pm pj] at pb
      rw [←map_at hm gi] at gb
      rw [←map_at hm fj] at fa
      have pp := stage _ jw
      have fn := functions _ jw
      have gn := functions _ iw
      rw [←map_at pp pb] at fa
      rwa [map_at gn gb,map_at fn fa]
    · rintro ⟨by',rt⟩
      refine ⟨⟨_,(ym.2 _ iw).2,by'⟩,fun j jw ji => ?_⟩
      have bj : M.mem b (M.app Y (M.succ j)) := ji ▸ by'
      have pb := (stage _ jw).2 _ bj
      exact ⟨_,_,_,_,_,_,(pm.2 _ jw).2,(hm.2 _ jw).2,(hm.2 _ iw).2,
        pb.2,((functions _ iw).2 _ by').2,((functions _ jw).2 _ pb.1).2,rt _ jw ji.symm⟩
  obtain ⟨D,dm,rd⟩ := select r (by
    intro i iw
    obtain ⟨F,f⟩ := M.cut (M.app Y i) (push i env)
      (fun s => NativeTowerStrictTest M (s 2) (s 3) (s 4) (s 5) (s 1) (s 0)) spec
    change ∀ a, M.mem a F ↔ M.mem a (M.app Y i) ∧ NativeTowerStrictTest M Y P H M.omega i a at f
    have each a : M.mem a F ↔ NativeTowerStrictTest M Y P H M.omega i a :=
      (f _).trans ⟨And.right,fun ht => ⟨((tRead _ iw _).mp ht).1,ht⟩⟩
    refine ⟨F,(M.laws.power_spec _ _).mpr ?_,each⟩
    intro a af
    exact (M.laws.union_spec _ _).mpr ⟨_,(ym.2 _ iw).1,((f _).mp af).1⟩)
  have dSub i (iw : M.mem i M.omega) : M.sub (M.app D i) (M.app Y i) :=
    fun b bD => ((tRead _ iw _).mp ((rd _ iw _).mp bD)).1
  have dLarge i (iw : M.mem i M.omega) : M.mem (M.app D i) (M.app N i) := by
    by_cases e : ∃ j, M.mem j M.omega ∧ M.succ j = i
    · obtain ⟨j,jw,rfl⟩ := e
      obtain ⟨F,f,good⟩ := large _ jw
      apply (fil _ iw).2.2 _ _ f ?_ (dSub _ iw)
      intro b bf
      apply (rd _ iw _).mpr
      apply (tRead _ iw _).mpr
      refine ⟨sc _ _ iw f _ bf,fun k kw eq => ?_⟩
      have jEq := native_internal_successor_inj kw jw eq
      subst k
      exact good _ bf
    · apply (fil _ iw).2.2 _ _ (fil _ iw).1 ?_ (dSub _ iw)
      intro b by'
      exact (rd _ iw _).mpr ((tRead _ iw _).mpr ⟨by',fun j jw ji => (e ⟨_,jw,ji⟩).elim⟩)
  obtain ⟨G,gm,gr⟩ := complete _ _ dm (fun i iw => ⟨dLarge _ iw,dSub _ iw⟩)
  obtain ⟨C,c⟩ := M.relate M.omega (M.sUnion V) (push D (M.env G))
    (fun s => (∃ U, M.atPair (s 2) (s 0) U ∧ M.mem (s 1) U) ∧ M.sub (s 1) (s 3))
    (by sets16410)
  change M.Rel M.omega (M.sUnion V) C
    (fun i b => (∃ U, M.atPair D i U ∧ M.mem b U) ∧ M.sub b G) at c
  obtain ⟨A,am,ar⟩ := select c (by
    intro i iw
    obtain ⟨a,ad,ag⟩ := gr _ iw
    exact ⟨a,(M.laws.union_spec _ _).mpr ⟨_,(ym.2 _ iw).1,dSub _ iw _ ad⟩,
      ⟨_,(dm.2 _ iw).2,ad⟩,ag⟩)
  have inD i (iw : M.mem i M.omega) : M.mem (M.app A i) (M.app D i) := by
    obtain ⟨⟨S,ds,as'⟩,_⟩ := ar _ iw
    exact (map_at dm ds).symm ▸ as'
  have inY i (iw : M.mem i M.omega) := dSub _ iw _ (inD _ iw)
  have coh : StageCoherence M A Y P := by
    intro i iw
    have sw := M.laws.infinity.1.2 _ iw
    have aw := inY _ iw
    have bw := inY _ sw
    let a := M.app A i
    let b := M.app A (M.succ i)
    let t := M.app (M.app P i) b
    have ty := (stage _ iw).2 _ bw
    obtain ⟨S,tm,am'⟩ := same_domain _ _ _ iw ty.1 aw
    have tg : M.sub t G := fun z zt => (ar _ sw).2 _ (restrict _ _ iw bw _ zt)
    refine ⟨aw,model_word_eq_of_eval tm am' ?_⟩
    intro x xs
    have u := (tm.2 _ xs).2
    have v := (am'.2 _ xs).2
    exact (map_at gm (tg _ u)).symm.trans (map_at gm ((ar _ iw).2 _ v))
  exact descending_stage_functions_no_coherent_labels hm am functions coh (fun i iw => by
    have sw := M.laws.infinity.1.2 _ iw
    exact ((tRead _ sw _).mp ((rd _ sw _).mp (inD _ sw))).2 _ iw rfl)

end IU13B1.Large
