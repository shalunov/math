import IU881RecordSigma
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
theorem recordV (t : Num A i) (w : RV A y) :
    D A (fun r => recordTag d (i r) (y r)) :=
  (tape_ex (F:=fun i x => follows d x i) (fun i x => followsD d x i) w).and
    ((tagOfV d w).eq t)

def traceAt (a i b : N M) (x : Real M) :=
  recordTag d a x ∧ digit x (lo (hi a) +ₘ i) = b

theorem traceV {r : Γ → N M} (u : Num A i) (w : Num A j) (v : Num A r) (h : RV A y) :
    D A (fun t => traceAt d (i t) (j t) (r t) (y t)) :=
  (recordV d u h).and ((digitV h (u.hi.lo.add w)).eq v)

theorem trace_test (ad : AD M) (a i b : N M) : BTest M (traceAt d a i b) :=
  (record_test d ad a).conj (digit_test _ _)

def traceStep (a i b c : N M) (x : Real M) :=
  traceAt d a i c x ∧ b = predict d 2 c (observes d x)

theorem trace_next (a i b : N M) (x : Real M) :
    (∃ c, traceStep d a i b c x) ↔ traceAt d a (S i) b x := by
  have u (g : recordTag d a x) :
      digit x (lo (hi a) +ₘ S i) =
        predict d 2 (digit x (lo (hi a) +ₘ i)) (observes d x) := by
    rw [ps,← g.2,tagOf,hi_cp,lo_cp]
    exact (restart_spec d g.1).1 _ (leP _ _)
  constructor
  · rintro ⟨c,⟨p,rfl⟩,e⟩
    exact ⟨p,(u p).trans e.symm⟩
  rintro ⟨p,e⟩
  exact ⟨_,⟨p,rfl⟩,e.symm.trans (u p)⟩

theorem traceD (a : N M) (u : Num A i) (w : Num A j) :
    D A (fun t => byRecord d (traceAt d a (i t) (j t))) := by
  apply D.allN; apply D.ex
  apply D.and (tinyV d.μ (V.last _) (Num.norm (V.last A)).up)
  apply D.exN; apply D.allR; apply D.allR
  have x := (RV.view (V.last A.up.up.up)).up
  have y := RV.view (V.last A.up.up.up.up)
  have n := (Num.norm (V.last A.up.up)).up.up
  have b := (V.last A.up).up.up.up
  have v := u.up.up.up.up.up
  have l := w.up.up.up.up.up
  exact (x.v.mem b).neg.imp ((y.v.mem b).neg.imp ((sameRecordV d n x y).imp ((traceV d (Num.const a) v l x).iff (traceV d (Num.const a) v l y))))

theorem trace_resolution (ad : AD M) (a i : N M) : ∀ b, byRecord d (traceAt d a i b) := by
  apply D.ind (r:=fun t => ∀ b, byRecord d (traceAt d a t b)) _ _ _ i
  · apply D.allN
    exact traceD d a (Num.norm (V.root M)).up (Num.norm (V.last _))
  · intro b
    apply trivial_test d (n:=0)
    have y (x : Real M) (g : ∃ j, follows d x j) :
        traceAt d a 0 b x ↔ tagOf d x = a ∧ hi (hi a) = b := by
      unfold traceAt recordTag
      rw [and_iff_right g,p0]
      apply and_congr_right
      intro e; rw [← e,tagOf,hi_cp,hi_cp,lo_cp]
    intro x z t
    rw [y x t.1,y z t.2.1,t.2.2.1]
  intro j h b
  have g : tapeSequence M (traceStep d a j b) := fun i w =>
    (traceV d (Num.const _) (Num.const _) i w).and
      ((Num.const _).eq (predictV d 2 i (observationV _ _ w)))
  have r (c) : BTest M (traceStep d a j b c) ∧ byRecord d (traceStep d a j b c) := by
    by_cases p : Level (digitDepth (lo (hi a) +ₘ j)) c
    · have f : BTest M (fun y => b = predict d 2 c y) :=
        (predict_borel d ad p 2 b).neg.of_iff fun _ => not_not
      exact ⟨(trace_test d ad a j c).conj (obs_test d f),(h c).conj (byRecord_obs d f)⟩
    have v (x : Real M) : ¬traceStep d a j b c x := fun t => p ⟨x,t.1.2.symm⟩
    exact ⟨(test_const M False).of_iff (fun x => iff_of_false id (v x)),
      trivial_test d (n:=0) (fun x z _ => iff_of_false (v x) (v z))⟩
  exact (byRecord_ex d g (fun i => (r i).1) (fun i => (r i).2)).congr
    (fun x _ => trace_next d a j b x)
end IU881.Freeze.Block.Fourier
