import IU881ReadTag
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block.Fourier
open IU862.Native.Arithmetic hiding add_assoc mul_add mul_zero mul_comm mul_assoc
open IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}
open IU821FO (pow pow_pos stretch stretchD stretch_zero stretch_s)
local infixl:70 " *ₘ " => IU862.Native.Arithmetic.times
local infixl:65 " +ₘ " => plus
open IU821FO (Level extend InCyl Cyl cyl_eq own)
variable {β r s : Nat} {u v : N M}
open IU821FO (cylD)
open IU821FO (agreeCyl unword unword_cyl)
variable {objs : N M → M.obj} {meas : M.obj → M.obj}
variable {Φ : N M → Real M → M.obj}
variable {s₁ s₂ s₃ s₄ δ ε : SR M} {Ψ : N M → Real M → M.obj}
variable {J K L₁ L₂ : N M → SR M}
variable {r₁ r₂ : SR M}
variable {Z₁ Z₂ : N M → Real M → M.obj}
variable {R₁ : N M → N M → Real M → M.obj}

theorem digit_test (n a : N M) : BTest M (fun x => digit x n = a) := by
  by_cases h : Level (digitDepth n) a
  · apply (test_mem (prefix_borel a)).of_iff
    intro x
    rw [inputCell_spec,view_eq,and_iff_right (show M.mem x.v (IU882.C M) from (M.power_spec _ _).mpr x.sub),canonical_word h x]
    exact eq_comm
  exact (test_const M False).of_iff fun x => iff_of_false id (fun e => h ⟨x,e.symm⟩)

theorem obs_test {R : Real M → Prop} (h : BTest M R) :
    BTest M (fun x => R (observes d x)) := by
  apply (test_mem (pull_borel d.e h.borel)).of_iff
  intro x
  rw [pull_mem,view_eq,and_iff_right (show M.mem x.v (IU882.C M) from (M.power_spec _ _).mpr x.sub),tapeSet_real h.code]
  rfl

def matchesAt (i : N M) (x : Real M) := digit x (S i) = predict d 2 (digit x i) (observes d x)

theorem matchesV (v : Num A i) (w : RV A y) : D A (fun t => matchesAt d (i t) (y t)) :=
  (digitV w v.s).eq (predictV d 2 (digitV w v) (observationV _ _ w))

theorem match_test (ad : AD M) (i : N M) : BTest M (matchesAt d i) := by
  let P := fun a (x : Real M) => digit x i = lo a ∧ digit x (S i) = hi a ∧
    hi a = predict d 2 (lo a) (observes d x)
  have c : tapeSequence M P := fun a v =>
    ((digitV v (Num.const _)).eq a.lo).and (((digitV v (Num.const _)).eq a.hi).and
      (a.hi.eq (predictV d 2 a.lo (observationV _ _ v))))
  have p (a : N M) : BTest M (P a) := by
    have t := digit_test i (lo a)
    by_cases h : Level (digitDepth i) (lo a)
    · have u := obs_test d (predict_borel d ad h 2 (hi a))
      exact t.conj ((digit_test _ _).conj (u.neg.of_iff fun _ => not_not))
    exact (test_const M False).of_iff fun x => iff_of_false id (fun v => h ⟨x,v.1.symm⟩)
  apply (test_ex c p).of_iff
  intro x
  constructor
  · rintro ⟨a,b,e,v⟩
    unfold matchesAt; rw [b,e,v]
  intro e
  refine ⟨cp (digit x i) (digit x (S i)),?_⟩
  unfold P; rw [lo_cp,hi_cp]; exact ⟨rfl,rfl,e⟩

theorem follows_test (ad : AD M) (n : N M) : BTest M (fun x => follows d x n) :=
  test_all (J:=fun i x => n ≤ i → matchesAt d i x)
    (fun i v => ((Num.const _).le i).imp (matchesV d i v))
    (fun i => (test_const M _).implies (match_test d ad i))

theorem restart_test (ad : AD M) (n : N M) :
    BTest M (fun x => Machine.Smallest (follows d x) n) :=
  (follows_test d ad n).conj (test_all (J:=fun i x => i < n → ¬follows d x i)
    (fun i v => (i.lt (Num.const n)).imp (followsD d v i).neg)
    (fun i => (test_const M _).implies (follows_test d ad i).neg))

def recordTag (a : N M) (x : Real M) := (∃ n, follows d x n) ∧ tagOf d x = a

theorem record_test (ad : AD M) (a : N M) : BTest M (recordTag d a) := by
  let n := lo (hi a)
  by_cases f : cp (lo a) (cp n (hi (hi a))) = a
  case neg =>
    apply (test_const M False).of_iff
    intro x
    refine iff_of_false id ?_
    rintro ⟨_,rfl⟩
    apply f; simp only [n,tagOf,lo_cp,hi_cp]
  have t := (slot_test (M:=M) 0 (lo a)).conj
    ((restart_test d ad n).conj (digit_test n (hi (hi a))))
  apply t.of_iff
  intro x
  constructor
  · rintro ⟨u,v,w⟩
    have p : ∃ i, follows d x i := ⟨n,v.1⟩
    refine ⟨p,?_⟩
    rw [tagOf,u,(restart_spec d p).eq v,w]
    exact f
  rintro ⟨g,rfl⟩
  simp only [n,tagOf,lo_cp,hi_cp]
  exact ⟨trivial,restart_spec d g,trivial⟩
end IU881.Freeze.Block.Fourier
