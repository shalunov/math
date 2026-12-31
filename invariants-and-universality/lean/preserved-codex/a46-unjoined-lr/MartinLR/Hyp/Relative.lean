import MartinLR.Hyp.Marks
import YuDCNative
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Hyp
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {s f : Fn M} {x y b g r : Real M} {n m i j k e t u v w : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}

namespace Marks
open RR.Internal
variable {P : Real M → Prop} {o a z : Real M}

theorem survivor0 (x : Real M) : ∃ y, ¬OpenAt (Joint.test x) 0 y := by
  have l : (1 : N M) < pow 1 := by
    rw [pow,show (1 : N M) = S 0 from rfl,stretch_s,stretch_zero,ps,p0]
    exact next _
  exact survivor l (fun n => (Joint.exact_mass x 0 n).2)

theorem right_join (a b : Real M) : right (join a b) = b :=
  Real.by_bit (fun i => (right_bit _ _).trans (join_spec a b i).2)

theorem right_prefix (z : Real M) (n : N M) :
    Cyl (right (sample (Cyl z n))) (rank n) = Cyl (right z) (rank n) := by
  apply cyl_eq
  intro i l
  rw [right_bit,right_bit]
  apply Eq.symm
  apply agreeCyl (sample_mem (Cyl z n))
  rcases parity n with ⟨j,rfl|rfl⟩ <;> simp only [rank,div_even,div_odd,lo_cp] at l
  · exact evlt l
  exact trans (evlt l) (next _)

def tailClass (x z : Real M) :=
  ¬OpenAt (Joint.test (join x (left z))) 0 (right z)

def horizon (w : N M) := rank (lo w)
def oldWord (w : N M) := Cyl (left (sample w)) (horizon w)
def newWord (w : N M) := Cyl (right (sample w)) (horizon w)
def oracleWord (x : Real M) (w : N M) :=
  Cyl (join (sample (Cyl x (horizon w))) (sample (oldWord w))) (horizon w)

theorem read_prefix (x z : Real M) (n : N M) :
    oracleWord x (Cyl z n) = Cyl (join x (left z)) (rank n) ∧
    newWord (Cyl z n) = Cyl (right z) (rank n) := by
  have e : horizon (Cyl z n) = rank n := by rw [horizon,Cyl,lo_tab]
  rw [oracleWord,newWord,oldWord,e,right_prefix,left_prefix]
  refine ⟨?_,rfl⟩
  apply Eq.symm
  apply cyl_eq
  exact (join_agree (agreeCyl (sample_mem _)) (agreeCyl (sample_mem _))).mono (leP _ _)

theorem conditional_check (x : Real M) :
    Check (bit x) (fun w =>
      stage (Joint.test (sample (oracleWord x w))) 0 (horizon w) (sample (newWord w))) := by
  open Computes in
    have h : Computes (bit x) horizon := ((compDiv _).ap ident.left).left
    have v : Computes (bit x) oldWord := by
      apply Computes.tab (r:=fun w => bit (Marks.left (sample w))) h
      exact (samplePC ident.left (ident.right.add ident.right)).cong fun _ => (left_bit _ _).symm
    have r : Computes (bit x) newWord := by
      apply Computes.tab (r:=fun w => bit (Marks.right (sample w))) h
      exact (samplePC ident.left (ident.right.add ident.right).succ).cong fun _ =>
        (right_bit _ _).symm
    have q := Computes.tab (r:=fun _ => bit x) h ((Computes.self (bitIn x)).ap ident.right)
    exact Joint.stage_check (join_prefix q v h) (kon 0) h r

theorem check_iff (x z : Real M) (n : N M) :
    stage (Joint.test (sample (oracleWord x (Cyl z n)))) 0
      (horizon (Cyl z n)) (sample (newWord (Cyl z n))) ↔
    stage (Joint.test (join x (left z))) 0 (rank n) (right z) := by
  have a := read_prefix x z n
  have e : horizon (Cyl z n) = rank n := by rw [horizon,Cyl,lo_tab]
  rw [a.1,a.2,e,← Joint.same_stage (agreeCyl (sample_mem _))]
  have l := agreeCyl (sample_mem (Cyl (right z) (rank n)))
  exact ⟨stageL _ _ _ _ _ (fun _ q => (l _ q).symm),stageL _ _ _ _ _ l⟩

theorem conditional_effective (x : Real M) : Effective x (tailClass x) := by
  refine ⟨_,conditional_check x,fun z => ?_⟩
  rw [tailClass,covered]
  constructor
  · exact fun h n t => h ⟨_,(check_iff x z n).mp (zero_test.mp t)⟩
  rintro v ⟨n,t⟩
  exact v (ev n) (zero_test.mpr ((check_iff x z _).mpr
    (by rw [rank,div_even,lo_cp];exact t)))

/-- Exact relative-test construction of the appended class in the LR
note. Every old member extends. The least suffix is random over the
input joined with the old point. The separate append_mark theorem gives
a genuine joint random extension independently of van Lambalgen. -/
theorem relative_extension {K : Real M} (k : Full K) (p : Effective x P)
    (v : Minimum o P a) :
    let Q := fun z => P (left z) ∧ tailClass x z
    Effective x Q ∧ (∀ y, P y → ∃ z, Q (join y z)) ∧
      ∃ y, Minimum (sumOrd o (bits K)) Q (join a y) ∧
        Minimum (bits K) (fun z => ¬OpenAt (Joint.test (join x a)) 0 z) y ∧
        MartinLof (join x a) y := by
  refine ⟨p.left.inter (conditional_effective _),?_,?_⟩
  · intro y q
    obtain ⟨z,h⟩ := survivor0 (join x y)
    exact ⟨z,by rw [left_join];exact q,by rw [tailClass,left_join,right_join];exact h⟩
  let U := fun z => ¬OpenAt (Joint.test (join x a)) 0 z
  have e : Effective (join x a) U := universal_effective _ _
  obtain ⟨y,t⟩ := minimum (P:=U) (bits_full k) e.region e.closed (survivor0 _)
  have s : (fun z => tailClass x (join a z)) = U := by
    funext z
    simp only [tailClass,left_join,right_join,U]
  exact ⟨y,append_min (Q:=tailClass x) v (by rw [s];exact t),t,
    (Joint.test_exact _ _).mpr (fun l => t.1 (l 0))⟩

theorem first_mark (x : Real M) :
    ∃ a, Minimum (natural M) (fun z => ¬OpenAt (Joint.test x) 0 z) a ∧
      RandomMark x (natural M) a := by
  have e := universal_effective x 0
  obtain ⟨a,p⟩ := minimum (natFull M) e.region e.closed (survivor0 _)
  exact ⟨a,p,(Joint.test_exact _ _).mpr (fun l => p.1 (l 0)),_,e,p⟩

end Marks
end MartinLR.Hyp
