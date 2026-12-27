import IU881SliceNull
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding

def selectedBit (n k b : N M) (x : Real M) :=
  refinedBit d n (Cyl x k) (flipIndex d n x) b (observes d x)

theorem selectedBitV (n b : N M) (u : Num A i) (v : RV A y) :
    V A (fun t => selectedBit d n (i t) b (y t)) :=
  refinedBitV d n (cylD v u) (flipIndexV d n v) (Num.const b) (observationV _ _ v)

theorem selected_cut (ad : AD M) (n k : N M) (t : b = 0 ∨ b = 1) (x : Real M) :
    M.mem (selectedBit d n k b x) (NumberCuts M) ∧ M.sub (selectedBit d n k b x) (CutOne M) := by
  have c := refined_unit d ad n (flipIndex d n x) (k:=k) ⟨x,rfl⟩ t
  exact ⟨c.r.cut _,c.b _⟩

def splitWitness (n b k a j l : N M) (q r : QPos M) (x : Real M) :=
  n < k ∧ QLt q r ∧ cutHas (CutOne M) r ∧ M.mem x.v (flipCore d n) ∧
  a = Cyl x k ∧ flipIndex d n x = j ∧ flipIndex d n (orbitFlip n x) = l ∧
  ¬ cutHas (selectedBit d n k b x) q ∧ cutHas (selectedBit d n k b (orbitFlip n x)) r

def splitBank (n b i : N M) :=
  splitWitness d n b (lo i) (lo (hi i)) (lo (hi (hi i))) (lo (hi (hi (hi i))))
    (qRead M (lo (hi (hi (hi (hi i))))).v) (qRead M (hi (hi (hi (hi (hi i))))).v)

theorem splitWitnessD (n b : N M) {a l : Γ → N M} (s : Num A i) (t : Num A a)
    (p : Num A j) (q : Num A l) (r : V A f) (w : V A g) (v : RV A y) :
    D A (fun z => splitWitness d n b (i z) (a z) (j z) (l z)
      (qRead M (f z)) (qRead M (g z)) (y z)) := by
  have o := orbitFlip_rv n v
  exact D.and ((Num.const n).lt s) (D.and (dObjQLt r w) (D.and ((qReadV w).mem (V.const _))
    (D.and (v.v.mem (V.const _)) (D.and (t.eq (cylD v s)) (D.and ((flipIndexV d n v).eq p)
      (D.and ((flipIndexV d n o).eq q) (D.and ((qReadV r).mem (selectedBitV d n b s v)).neg
        ((qReadV w).mem (selectedBitV d n b s o)))))))))

theorem split_code (n b : N M) : tapeSequence M (splitBank d n b) :=
  fun i v => splitWitnessD d n b i.lo i.hi.lo i.hi.hi.lo i.hi.hi.hi.lo
    i.hi.hi.hi.hi.lo.v i.hi.hi.hi.hi.hi.v v

theorem split_null (ad : AD M) (n k a j l : N M) (t : b = 0 ∨ b = 1) (q r : QPos M) :
    zeroEvent M d.μ (splitWitness d n b k a j l q r) := by
  have c : Region M (splitWitness d n b k a j l q r) := by
    intro Γ A y v
    have e := splitWitnessD d n b (Num.const k) (Num.const a) (Num.const j) (Num.const l)
      (V.const (qCode q)) (V.const (qCode r)) v
    simpa only [qRead_code] using e
  by_cases z : ∃ x, splitWitness d n b k a j l q r x
  · obtain ⟨x,h,s,u,_,rfl,_⟩ := z
    have p := ((refined_unit d ad n j (k:=k) ⟨x,rfl⟩ t).r.has q).neg
    have g := (refined_unit d ad n l (k:=k) ⟨orbitFlip n x,rfl⟩ t).r.has r
    have y := slice_borel d n (Cyl x k) j l p g
    have v := flip_core_borel d n
    have e := borel_meet y v
    have eq : tapeSet M (splitWitness d n b k (Cyl x k) j l q r) =
        TapeMeet M (pairSlice d n (Cyl x k) j l (lowRefined d n (Cyl x k) j b q)
          (highRefined d n (Cyl (orbitFlip n x) k) l b r)) (flipCore d n) := by
      apply event_congr c e
      intro w
      rw [tapeMeet_spec]
      by_cases f : M.mem w.v (flipCore d n)
      · have i : Level k (Cyl x k) := ⟨x,rfl⟩
        have o : Level k (Cyl (orbitFlip n x) k) := ⟨orbitFlip n x,rfl⟩
        rw [core_slice d n _ j l p g w f,and_iff_left f,splitWitness,and_iff_right h,
          and_iff_right s,and_iff_right u,and_iff_right f,canonical_word i]
        apply and_congr_right
        intro a
        have e' := (canonical_word o _).mp ((flip_word_iff n k x w).mp ((canonical_word i _).mpr a))
        apply and_congr_right
        rintro rfl
        apply and_congr_right
        rintro rfl
        rw [a,e']
        rfl
      exact iff_of_false (fun a => f a.2.2.2.1) (fun a => f a.2)
    unfold zeroEvent
    rw [eq]
    exact ⟨e,(conull_meet d.m y v (flip_core_full d n)).symm.trans (separated_slice_null d ad j l x h t s u)⟩
  have e : tapeSet M (splitWitness d n b k a j l q r) = M.empty :=
    eqSub (fun w f => (z ⟨_,((tapeSet_mem c w).mp f).2⟩).elim) (subNil _)
  unfold zeroEvent
  rw [e]
  exact ⟨borel_empty M,d.m.1.2.1⟩

end IU881.Freeze
