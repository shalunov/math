import RR.ModelMarginal
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Reading
variable {a r' : Real M} {U : Real M} {b t d L : N M} {P Q : Real M → Prop}

variable {mode : Bool}

/-- A mark means that a finite subunion already exceeds the conditional
threshold inside a cylinder. -/
def Above (C : Real M) (i : N M) (a : Real M) (m : N M) :=
  ∃ n, m ≤ n ∧ ¬ Exit.Gain (precision i) (amt universeSet a m n) (amt (stage C i n) a m n)

theorem stageAmtD (C : Real M) {u v w : Γ → N M} {z : Γ → Real M}
    (i : Num A w) (a : RV A z) (m : Num A u) (n : Num A v) :
    Num A (fun q => amt (stage C (w q) (v q)) (z q) (u q) (v q)) := by
  apply countD (P:=fun q => slice (onBlock (stage C (w q) (v q)) (z q) (u q)) (v q))
  apply D.exR
  let t := (Num.norm (V.last A)).up
  let x := RV.view (V.last A.up)
  exact (t.eq (cylD x n.up.up)).and ((agreeD a.up.up x m.up.up).and
    (stageD (RV.const _) i.up.up n.up.up x))

theorem aboveD (C : Real M) {u w : Γ → N M} {z : Γ → Real M}
    (i : Num A w) (a : RV A z) (m : Num A u) :
    D A (fun q => Above C (w q) (z q) (u q)) := by
  apply D.exN
  let n := Num.norm (V.last A)
  let c := amtD (univR M) a.up m.up n
  let p := stageAmtD C i.up a.up m.up n
  have j : Num A.up (fun x => precision (w x.1)) := ((Num.const _).add i.up.s).s.s
  exact (m.up.le n).and (((stretchD p j).add c).le (stretchD c j)).neg

theorem above_eq {a x : Real M} (C : Real M) (i : N M) (h : Agree a x m) :
    Above C i a m ↔ Above C i x m := by
  have r (P : Real M → Prop) (n) : amt P a m n = amt P x m n := by
    have g : onBlock P a m = onBlock P x m := by
      funext y;apply propext
      exact ⟨fun ⟨v,p⟩ => ⟨fun k l => (h k l).symm.trans (v k l),p⟩,
        fun ⟨v,p⟩ => ⟨fun k l => (h k l).trans (v k l),p⟩⟩
    rw [amt,g]; rfl
  unfold Above
  apply exists_congr
  intro n
  rw [r,r]

theorem marks (C : Real M) :
    ∃ R, ∀ i m x, Trigger R i m x ↔ Above C i x m := by
  let t := Num.norm (V.root M)
  obtain ⟨R,e⟩ := mark_set (fun i w => Above C i (sample w) (lo w))
    (aboveD C t.lo (sampleD t.hi) t.hi.lo)
  refine ⟨R,fun i m x => ?_⟩
  rw [Trigger,bit_one]
  change Mark R i (Cyl x m) ↔ _
  rw [e,Cyl,lo_tab]
  exact (above_eq C i (agreeCyl (sample_mem _))).symm

theorem partition (l : m ≤ n) (r : Region M P) (o : Local n P) (a : Real M) :
    amt universeSet a m n = plus (amt P a m n) (amt (fun x => ¬ P x) a m n) := by
  apply size_add (blockR r _ _) (blockR (fun x => (r x).neg) _ _) (blockL o _ l)
  · exact fun _ t w => w.2 t.2
  intro x
  constructor
  · rintro ⟨t,_⟩
    exact (Classical.em (P x)).imp (fun v => ⟨t,v⟩) (fun v => ⟨t,v⟩)
  exact fun z => ⟨z.elim And.left And.left,trivial⟩

theorem arithmetic {x y z : N M} (e : x = plus y z) (p : ¬ Exit.Gain b x y) :
    stretch z b ≤ x := by
  apply drop_add (a:=stretch y b)
  have k : stretch x b ≤ plus (stretch y b) x :=
    le_of_lt ((total _ _).resolve_left p)
  rw [e,stretch_add] at k
  rwa [e]

theorem gap_next {x y z : N M} (h : Exit.Gain b x y) (q : z ≤ y) :
    Exit.Gain (S b) x z := by
  have v := ll (monoL x (stretch_mono b q)) h
  rw [Exit.Gain,stretch_s,stretch_s,add_assoc]
  exact sum_mono (ll (leP _ _) v) v

end Reading
end RR.Internal
