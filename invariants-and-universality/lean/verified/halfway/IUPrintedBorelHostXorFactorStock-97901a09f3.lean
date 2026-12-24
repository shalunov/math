import IUPrintedBorelHostContinuousSectionStock

open Set Function Filter TopologicalSpace
open scoped Classical Topology
namespace InvariantsUniversality.MarkedTable
open InvariantsUniversality.Transport.SimultaneousImprovement

noncomputable section

structure HostTapeLiftState where
  len : ℕ
  run : FairTape→FairTape
  continuous_run : Continuous run

def hostTapeLiftNext (U : Set (FairTape×FairTape)) (hU : IsOpen U)
    (dense : ∀ z : FairTape,Dense {x : FairTape | (z,x)∈U}) (p : HostTapeLiftState) :
    {q : HostTapeLiftState // p.len<q.len ∧
      ∀ z x,x∈hostTapeCylinder q.len (q.run z)→x∈hostTapeCylinder p.len (p.run z) ∧ (z,x)∈U} :=
  Classical.choice (by
    obtain ⟨L,q,hL,hq,ok⟩ := hostTapeLift_step U hU dense p.len p.run p.continuous_run
    exact ⟨⟨⟨L,q,hq⟩,hL,ok⟩⟩)

def hostTapeLiftStage (U : ℕ→Set (FairTape×FairTape)) (hU : ∀ i,IsOpen (U i))
    (hD : ∀ i (z : FairTape),Dense {x : FairTape | (z,x)∈U i}) :
    ℕ→HostTapeLiftState
  | 0 => ⟨0,fun _ _=>false,continuous_const⟩
  | n+1 => (hostTapeLiftNext (U n) (hU n) (hD n) (hostTapeLiftStage U hU hD n)).val

set_option maxHeartbeats 900000 in
theorem hostTapeLift_open_dense (U : ℕ→Set (FairTape×FairTape)) (hU : ∀ i,IsOpen (U i))
    (hD : ∀ i (z : FairTape),Dense {x : FairTape | (z,x)∈U i}) :
    ∃ u : FairTape→FairTape, Continuous u ∧ ∀ n z,(z,u z)∈U n := by
  let p := hostTapeLiftStage U hU hD
  have hlt (n : ℕ) : (p n).len<(p (n+1)).len :=
    (hostTapeLiftNext (U n) (hU n) (hD n) (p n)).property.1
  have hmono : Monotone (fun n=>(p n).len) := monotone_nat_of_le_succ fun n=>(hlt n).le
  have hbound (n : ℕ) : n≤(p n).len := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (hlt n))
  have hpres (n : ℕ) (z : FairTape) : (p (n+1)).run z∈hostTapeCylinder (p n).len ((p n).run z) :=
    ((hostTapeLiftNext (U n) (hU n) (hD n) (p n)).property.2 z _
      (hostTapeCylinder_self _ _)).1
  have hpresAll {n m : ℕ} (h : n≤m) (z : FairTape) :
      (p m).run z∈hostTapeCylinder (p n).len ((p n).run z) := by
    induction h with
    | refl => exact hostTapeCylinder_self _ _
    | @step m h ih =>
      intro i
      let j : Fin (p m).len := Fin.castLE (hmono h) i
      exact (hpres m z j).trans (ih i)
  let u (z : FairTape) (i : ℕ) := (p (i+1)).run z i
  refine ⟨u,continuous_pi_iff.2 (fun i=>(continuous_apply i).comp (p (i+1)).continuous_run),?_⟩
  have hu (n : ℕ) (z : FairTape) : u z∈hostTapeCylinder (p n).len ((p n).run z) := by
    intro i
    by_cases hi : n ≤ i.val + 1
    · exact hpresAll hi z i
    · have hn : i.val + 1 ≤ n := Nat.le_of_lt (Nat.lt_of_not_ge hi)
      let j : Fin (p (i.val+1)).len := ⟨i.val,(Nat.lt_succ_self _).trans_le (hbound _)⟩
      exact (hpresAll hn z j).symm
  intro n z
  exact ((hostTapeLiftNext (U n) (hU n) (hD n) (p n)).property.2 z _ (hu (n+1) z)).2

theorem continuous_hostTape_xor : Continuous xorDifference := by
  apply continuous_pi_iff.2
  intro i
  change Continuous (fun p : FairTape×FairTape=>Bool.xor (p.1 i) (p.2 i))
  have h : Continuous (fun p : FairTape×FairTape=>(p.1 i,p.2 i)) :=
    ((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd)
  exact (continuous_of_discreteTopology : Continuous (fun p : Bool×Bool=>Bool.xor p.1 p.2)).comp h

def hostTapeTranslate (z : FairTape) : FairTape ≃ₜ FairTape where
  toFun := fun x=>xorDifference (z,x)
  invFun := fun x=>xorDifference (z,x)
  left_inv := by
    intro x
    funext i
    change Bool.xor (z i) (Bool.xor (z i) (x i)) = x i
    cases z i <;> cases x i <;> rfl
  right_inv := by
    intro x
    funext i
    change Bool.xor (z i) (Bool.xor (z i) (x i)) = x i
    cases z i <;> cases x i <;> rfl
  continuous_toFun := continuous_hostTape_xor.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := continuous_hostTape_xor.comp (continuous_const.prodMk continuous_id)

theorem hostTapeLift_xor_denseGdelta {U V : Set FairTape}
    (hU : IsGδ U) (dU : Dense U) (hV : IsGδ V) (dV : Dense V) :
    ∃ u : FairTape→FairTape,Continuous u ∧ ∀ z,u z∈U ∧ xorDifference (z,u z)∈V := by
  obtain ⟨G,gOpen,eG⟩ := hU.eq_iInter_nat
  obtain ⟨H,hOpen,eH⟩ := hV.eq_iInter_nat
  let R (n : ℕ) := (Prod.snd : FairTape×FairTape→FairTape) ⁻¹' G n ∩ xorDifference ⁻¹' H n
  have gD (n : ℕ) : Dense (G n) := dU.mono (eG ▸ iInter_subset G n)
  have hD (n : ℕ) : Dense (H n) := dV.mono (eH ▸ iInter_subset H n)
  have dR (n : ℕ) (z : FairTape) : Dense {x : FairTape | (z,x)∈R n} :=
    (gD n).inter_of_isOpen_left ((hD n).preimage (hostTapeTranslate z).isOpenMap) (gOpen n)
  obtain ⟨u,cu,ok⟩ := hostTapeLift_open_dense R
    (fun n=>((gOpen n).preimage continuous_snd).inter ((hOpen n).preimage continuous_hostTape_xor)) dR
  refine ⟨u,cu,fun z=>?_⟩
  rw [eG,eH,mem_iInter,mem_iInter]
  exact ⟨fun n=>(ok n z).1,fun n=>(ok n z).2⟩

/-- Two Borel labels in an exact XOR rectangle reduction yield a
continuous reduction to the *same* comparison; no complexity or
continuity assumption on the original labels. -/
theorem hostTape_BorelLabels_continuousFactor
    (L M : FairTape→FairTape) (mL : Measurable L) (mM : Measurable M)
    (A : Set FairTape) (R : Set (FairTape×FairTape))
    (r : ∀ x y,xorDifference (x,y)∈A ↔ (L x,M y)∈R) :
    ∃ f : FairTape→FairTape×FairTape,Continuous f ∧ A=f ⁻¹' R := by
  obtain ⟨U,hU,dU,cL⟩ := hostTape_Borel_continuous_denseGdelta L mL
  obtain ⟨V,hV,dV,cM⟩ := hostTape_Borel_continuous_denseGdelta M mM
  obtain ⟨s,cs,ok⟩ := hostTapeLift_xor_denseGdelta hU dU hV dV
  let t (z : FairTape) := xorDifference (z,s z)
  have ct : Continuous t := continuous_hostTape_xor.comp (continuous_id.prodMk cs)
  refine ⟨fun z=>(L (s z),M (t z)),(cL.comp_continuous cs (fun z=>(ok z).1)).prodMk
    (cM.comp_continuous ct (fun z=>(ok z).2)),?_⟩
  ext z
  have h := r (s z) (t z)
  change xorDifference (replayShift (z,s z))∈A ↔ (L (s z),M (t z))∈R at h
  rw [xorDifference_replayShift] at h
  exact h

#print axioms hostTapeLift_open_dense
#print axioms hostTapeLift_xor_denseGdelta
#print axioms hostTape_BorelLabels_continuousFactor

end
end InvariantsUniversality.MarkedTable
