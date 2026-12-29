import RR.ModelTailCount
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Rounding
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Joint Radius
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}
variable {R B T E : Real M} {p q : Op M} {k n d h m : N M} {f g u x : Fn M}
variable {F C : N M → N M → Prop} {P : N M → Prop}

/-- The test event on the exchanged source, independent of the
selector, its record and the prefix actually selected. -/
def testRow (B : Real M) (q : Op M) (f g : Fn M) (k n m h i z : N M) :=
  Level h z ∧ Level n (hi (g i)) ∧
    stage (readings (pull q) B (fill (sample (f (lo (g i)))) (sample z) (S m) h))
      k n (sample (hi (g i)))

def gate (R T : Real M) (p : Op M) (f g : Fn M) (m i : N M) :=
  Agree (clean (focus p) R T (sample (f (lo (g i))))) (sample (hi (g i))) m

def gated (P : N M → Prop) (C : N M → N M → Prop) (i z : N M) := P i ∧ C i z

theorem testRowD (B : Real M) (q : Op M) (a : Inside f) (b : Inside g) (k n m h : N M) :
    SeqDef M (testRow B q f g k n m h) := by
  intro Γ A i z v w
  have t := (FnV.fixed b).call v
  have r := fillD (sampleD ((FnV.fixed a).call t.lo)) (sampleD w) (S m) h
  exact (levelD (Num.const _) w).and ((levelD (Num.const _) t.hi).and
    (stageD (runD (pull q) (dataD B r)) (Num.const _) (Num.const _) (sampleD t.hi)))

theorem gateD (R T : Real M) (p : Op M) (a : Inside f) (b : Inside g) (m : N M) :
    LocalPred M (gate R T p f g m) := by
  intro Γ A i v
  have t := (FnV.fixed b).call v
  exact agreeD (cleanD (focus p) R T (sampleD ((FnV.fixed a).call t.lo))) (sampleD t.hi)
    (Num.const _)

theorem gatedD (a : LocalPred M P) (b : SeqDef M C) : SeqDef M (gated P C) :=
  fun i z => (a i).and (b i z)

theorem gate_spec (B R T : Real M) (q p : Op M) (k : N M)
    (t : Lists (Level (S d)) (pow (S d)) f)
    (j : Lists (Outside (S d) n) (pow (plus (S d) n)) g) (e : extent (S m) h ≤ d)
    (l : m < n) (i z : N M) (a : i < pow (plus (S d) n)) :
    mixed (cell B R T q (focus p) f k n m) f g (S m) h (S d) i z ↔
      gated (gate R T p f g m) (testRow B q f g k n m h) i z := by
  obtain ⟨x,w,o,b,_⟩ := j.has a
  have y := change_spec t e b z
  have v := (fill_choice p R T (sample (f x)) (sample z) m h).2.1
  simp only [mixed,cell,gate,gated,testRow,o,lo_cp,hi_cp,y.2,slice_iff
    (windowL (.inr l) _ _ _),Window]
  constructor
  · rintro ⟨s,r,u,t⟩
    exact ⟨fun i l => (v _ l).symm.trans (u _ l),s,r,t⟩
  rintro ⟨u,s,r,t⟩
  exact ⟨s,r,fun i l => (v _ l).trans (u _ l),t⟩

theorem gated_energy (a : LocalPred M P) (b : SeqDef M C) (v : Inside u) (k h n : N M) :
    ballEnergy (gated P C) u k h n ≤ ballEnergy C u k h n := by
  have y : SeqDef M (gated P C) := gatedD a b
  have g {U : N M → N M → Prop} (z : SeqDef M U) :
      Inside (fun i => accum (contribution U u k i) h) := by
    apply graph_exists
    apply accum_param (Num.const _)
    exact contributionD z v k (Num.norm (V.root M)).up (Num.norm (V.last _))
  apply sum_sub (g y) (g b)
  intro i _
  apply sum_sub (f:=contribution (gated P C) u k i) (g:=contribution C u k i)
  · exact graph_exists (contributionD y v k (Num.const _) (Num.norm (V.root M)))
  · exact graph_exists (contributionD b v k (Num.const _) (Num.norm (V.root M)))
  intro j _
  by_cases e : P i
  · have f : gated P C i = C i := by funext w; simp only [gated,e,true_and]
    unfold contribution coefficient
    rw [f]
    exact refl _
  have z (t : N M) : count (fun w => gated P C i w ∧ bit (sample w) j = t) = 0 :=
    (Card.zero (fun _ h => e h.1.1)).value
  rw [contribution,coefficient,z,z,distance,cut0,p0,square,times_zero,ite_self]
  exact zle _

end RR.Internal.Rounding
