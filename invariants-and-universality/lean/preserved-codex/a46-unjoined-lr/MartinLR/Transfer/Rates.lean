import MartinLR.Transfer.Decay
import MartinLR.Transfer.Conflicts
import MartinLR.Transfer.Tails

/-! The cut parameters, with every large integer internal. The density
and trial estimates need no asymptotic real-valued inequalities. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Rounding
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

open Counting
namespace Rates
variable {i r h k s n : N M}

def samples (s : N M) := pow (4*s)
def ranks (s : N M) := pow (2*s)
def invDelta (s : N M) := pow (16*s)
def countTrials (s : N M) := pow (24*s)
def scales (s : N M) := pow (36*s)
def invChance (s : N M) := 4*ranks s*invDelta s

theorem product (x y : N M) : pow x*pow y = pow (x+y) :=
  (times_pow _ _).trans ((stretch_assoc 1 y x).symm.trans (congrArg pow (comm y x)))
theorem two : pow (1:N M) = 2 := by
  change pow (S (0:N M)) = 2
  rw [pow,stretch_s,stretch_zero,plus_eq]; grind
theorem four : pow (2:N M) = 4 := by
  rw [show (2:N M) = 1+1 by grind,←product,two]; grind

theorem scale_eq (i r h : N M) : Prediction.scale i r h = i+r+h+10 := by
  simp only [Prediction.scale,Prediction.five,ev,succ_add,plus_eq]; grind
theorem large (i r h : N M) : 10 ≤ Prediction.scale i r h := by
  rw [scale_eq]; exact leQ _ _
theorem draws (s : N M) : Prediction.draws s = samples s := by
  unfold Prediction.draws Prediction.four ev samples
  simp only [plus_eq]; exact congrArg pow (by grind)
theorem quota_eq (s : N M) :
    Prediction.quota s = pow (cut (6*s) 5) := by
  unfold Prediction.quota six three Prediction.five
  simp only [plus_eq,succ_add]; congr 2 <;> grind

theorem positive (s : N M) : 0 < invChance s :=
  RR.Internal.Energy.positive_times
    (RR.Internal.Energy.positive_times (ltS.mpr (zle _)) (pow_pos _)) (pow_pos _)

theorem enough (q : 10 ≤ s) : 4*s ≤ cut (6*s) 5 := by
  have w : 5 ≤ 2*s := by
    have t : 5 ≤ (10:N M) := by
      exact ll (show 5 ≤ (5+5:N M) from leP _ _) (.inl (by grind))
    rw [show 2*s=s+s by grind]
    exact ll (ll t q) (leP _ _)
  have p : 5+4*s ≤ 6*s := by
    rw [show 6*s=2*s+4*s by grind]
    exact monoL _ w
  apply drop_add (a:=(5:N M))
  rw [cut_eq (ll (leP _ _) p)]
  exact p

theorem length (q : 10 ≤ s) :
    2*invChance s*(4*Prediction.quota s) = countTrials s := by
  have v : 5 ≤ 6*s := by
    have a : 5 ≤ (10:N M) := ll (leP 5 5) (.inl (by rw [plus_eq]; grind))
    rw [show 6*s=s+5*s by grind]
    exact ll (ll a q) (leP _ _)
  have k := cut_eq v
  rw [plus_eq] at k
  unfold invChance ranks invDelta countTrials
  rw [quota_eq,←four,←two]
  simp only [product]
  simp only [two]
  exact congrArg pow (by grind)

theorem square_cost (s : N M) :
    pow (4*s) * samples s * countTrials s = invDelta s * invDelta s := by
  unfold samples countTrials invDelta
  simp only [product]
  exact congrArg pow (by grind)
theorem spacing_cost (s : N M) :
    pow (4*s)*samples s*countTrials s*ranks s*ranks s = scales s := by
  unfold samples countTrials ranks scales
  simp only [product]
  exact congrArg pow (by grind)

theorem trial_cost (q : 10 ≤ s) :
    pow (6*s)*samples s*ranks s ≤ pow (3*Prediction.quota s) := by
  unfold samples ranks
  rw [product,product,quota_eq]
  apply RR.Internal.Radius.pow_mono
  rw [show 6*s+4*s+2*s=3*(4*s) by grind]
  exact monotone 3 (ll (enough q) (le_of_lt (RR.Internal.Cubical.depth_large _)))

/-- One simultaneous bound for all sampled intervals and all starting
ranks. The partitions of the fair-output space can depend on both. -/
theorem count_failures {C : N M → N M → N M → Fn M} (q : 10 ≤ s)
    (defn : ∀ {Γ : Type u} {A : Ctx M Γ} {I J L V : Γ → N M},
      Num A I → Num A J → Num A L → Num A V →
      Num A (fun z => C (I z) (J z) (L z) (V z)))
    (trials : ∀ i, i < samples s → ∀ r, r < ranks s →
      let B := C i r
      (∀ y, y<n → B 0 y = 0) ∧
      (∀ j, j<countTrials s → ∀ y, y<n → B j y ≤ B (S j) y) ∧
      (∀ j, j<countTrials s → ∀ y, y<n → B (S j) y ≤ countTrials s) ∧
      ∀ j, j<countTrials s → ∃ H f : Fn M, Inside H ∧ Inside f ∧
        (∀ y, y<n → B j y = f (H y)) ∧
        ∀ a, tally (fun y => H y=a) n ≤
          invChance s*tally (fun y => H y=a ∧ Trials.step B j y) n) :
    pow (6*s)*tally (fun y => ∃ i, i < samples s ∧ ∃ r, r < ranks s ∧
      Trials.Low (C i r) (countTrials s) (Prediction.quota s) y) n ≤ n := by
  let k := countTrials s
  let m := Prediction.quota s
  let E := fun i r => Trials.Low (C i r) k m
  have t (i r) : Block.Table (C i r) := fun j y => defn (Num.const _) (Num.const _) j y
  have per (i) (h : i < samples s) (r) (u : r < ranks s) :
      pow (3*m) * tally (E i r) n ≤ n := by
    obtain ⟨a,b,c,d⟩ := trials i h r u
    apply Trials.tail (t i r) (positive s) a b c _ (length q)
    intro j z
    obtain ⟨H,f,v,w,g,l⟩ := d j z
    exact Trials.stratified v w (Trials.stepD (t i r) j) g l (t i r)
  have ed (i) : SeqDef M (E i) :=
    fun r y => (defn (Num.const _) r (Num.const _) y).lt (Num.const _)
  let A' := fun i => Spacing.sumEvent (E i) (ranks s)
  have d : SeqDef M A' := by
    intro Γ A I Y i y
    apply D.exN
    let r := Num.norm (V.last A)
    exact (r.lt (Num.const _)).and ((defn i.up r (Num.const _) y.up).lt (Num.const _))
  let U := fun a => ∃ i, i<samples s ∧ ∃ r, r<ranks s ∧ tally (E i r) n = a
  have pred : LocalPred M U := by
    intro Γ A I l
    apply D.exN
    let i := Num.norm (V.last A)
    apply (i.lt (Num.const _)).and
    apply D.exN
    let r := Num.norm (V.last A.up)
    apply (r.lt (Num.const _)).and
    exact (RR.Internal.Listing.Lottery.tallyD (P:=fun z => E (asN M z.1.2) (asN M z.2))
      ((defn i.up.up r.up (Num.const _) (Num.norm (V.last _))).lt (Num.const _))
      (Num.const _)).eq l.up.up
  have bound : Bounded U := by
    refine ⟨S n,?_⟩
    rintro _ ⟨i,_,r,_,rfl⟩
    exact ltS.mpr ((tally_card (P:=E i r) (fun y => ed i (Num.const _) y) _).subset
      (RR.Internal.Listing.segment_card n) (fun _ h => h.2))
  obtain ⟨b,⟨i,hi,r,hr,e⟩,u⟩ := maximum (p:=U) (f:=fun x => x) pred bound
    (graph_exists (Num.norm (V.root M))) ⟨_,0,pow_pos _,0,pow_pos _,rfl⟩
  have z : tally (Spacing.sumEvent A' (samples s)) n ≤ samples s*(ranks s*b) :=
    Spacing.union d (fun i l => Spacing.union (ed i) fun r v => u _ ⟨i,l,r,v,rfl⟩)
  apply ll (monotone _ z)
  rw [show pow (6*s)*(samples s*(ranks s*b))=(pow (6*s)*samples s*ranks s)*b by grind]
  have h := per i hi r hr
  rw [e] at h
  rw [show pow (6*s)*samples s*ranks s*b=b*(pow (6*s)*samples s*ranks s) by grind]
  apply ll (monotone _ (trial_cost q))
  exact ll (.inl (times_comm _ _)) h

end Rates
end MartinLR.Transfer

