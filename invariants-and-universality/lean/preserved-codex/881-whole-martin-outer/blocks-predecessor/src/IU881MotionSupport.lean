import IU881MotionSlices
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block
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
variable {l : N M} {c : N M} {m : Nat} {z : Real M}

variable {R₁ : N M → M.obj}

def dust (R₁ : N M → M.obj) (i : N M) (x : Real M) :=
  M.mem (R₁ i) (ActualBorel M) ∧ read M d.μ (R₁ i) = M.empty ∧ M.mem x.v (R₁ i)

def support (R₁ : N M → M.obj) :=
  ClopenDiff M (IU882.C M) (tapeSet M (fun x => ∃ i, dust d R₁ i x))

def codedBank (R₁ : N M → M.obj) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M}, Num A i → V A (fun t => R₁ (i t))

theorem dust_code (h : codedBank R₁) : tapeSequence M (dust d R₁) :=
  fun i v => ((h i).mem (V.const _)).and ((((V.const d.μ).rd (h i)).eq (V.const _)).and (v.v.mem (h i)))

theorem support_full (h : codedBank R₁) : fullEvent M d.μ (support d R₁) := by
  apply full_not_zero d.m
  apply null_ex d.m (dust_code d h)
  intro i
  have c : Region M (dust d R₁ i) := fun v => dust_code d h (Num.const i) v
  by_cases p : M.mem (R₁ i) (ActualBorel M) ∧ read M d.μ (R₁ i) = M.empty
  · have e := event_congr c p.1 (fun _ => ⟨fun g => g.2.2,fun g => ⟨p.1,p.2,g⟩⟩)
    unfold zeroEvent
    rw [e]
    exact p
  have u := event_congr c (borel_empty M)
    (fun _ => iff_of_false (fun g => p ⟨g.1,g.2.1⟩) (M.empty_spec _))
  unfold zeroEvent
  rw [u]
  exact ⟨borel_empty M,d.m.1.2.1⟩

variable (T₁ : Motion l m)

def rectangle (a b c c' j r : N M) (q s : QPos M) (x : Real M) :=
  M.mem x.v (joint d T₁) ∧ InCyl x a ∧ label d T₁ x = j ∧ label d T₁.inv (T₁.go x) = r ∧
    ¬ cutHas (estimate d T₁ j a c (observes d x)) q ∧
      cutHas (estimate d T₁.inv r b c' (observes d (T₁.go x))) s

def rectangles (i : N M) :=
  tapeSet M (rectangle d T₁ (lo (lo (lo i))) (hi (lo (lo i))) (lo (hi (lo i))) (hi (hi (lo i)))
    (lo (lo (hi i))) (hi (lo (hi i))) (qRead M (lo (hi (hi i))).v) (qRead M (hi (hi (hi i))).v))

theorem rectangles_code : codedBank (rectangles d T₁) := by
  intro Γ A i v
  apply vcut (V.const _)
  have x := RV.view (V.last A)
  have y := T₁.code x
  have u := v.up
  have a := u.lo.lo.lo
  have b := u.lo.lo.hi
  have c := u.lo.hi.lo
  have c' := u.lo.hi.hi
  have j := u.hi.lo.lo
  have r := u.hi.lo.hi
  exact D.and (x.v.mem (V.const _)) (D.and (inCylD x a) (D.and ((labelV d T₁ x).eq j)
    (D.and ((labelV d T₁.inv y).eq r)
      (D.and ((qReadV u.hi.hi.lo.v).mem (lawV d m (bankV d T₁ j) a c (observationV _ _ x))).neg
        ((qReadV u.hi.hi.hi.v).mem (lawV d m (bankV d T₁.inv r) b c' (observationV _ _ y)))))))

theorem rect_code (a b c c' j r : N M) (q s : QPos M) :
    rectangles d T₁ (cp (cp (cp a b) (cp c c')) (cp (cp j r) (cp (cp q.num q.den) (cp s.num s.den)))) =
      tapeSet M (rectangle d T₁ a b c c' j r q s) := by
  simp only [rectangles,lo_cp,hi_cp]
  change tapeSet M (rectangle d T₁ a b c c' j r (qRead M (qCode q)) (qRead M (qCode s))) = _
  rw [qRead_code,qRead_code]

theorem rect_region (a b c c' j r : N M) (q s : QPos M) :
    Region M (rectangle d T₁ a b c c' j r q s) :=
  fun x => D.and (x.v.mem (V.const _)) (D.and (inCylD x (Num.const _))
    (D.and ((labelV d T₁ x).eq (Num.const _)) (D.and ((labelV d T₁.inv (T₁.code x)).eq (Num.const _))
      (D.and ((V.const _).mem (lawV d m (V.const _) (Num.const _) (Num.const _) (observationV _ _ x))).neg
        ((V.const _).mem (lawV d m (V.const _) (Num.const _) (Num.const _) (observationV _ _ (T₁.code x))))))))

theorem rect_null (ad : AD M) (e : fullEvent M d.μ (joint d T₁)) (j r : N M)
    {c' : N M} (h : Level k a) (h' : Level k b) (u : belowWord m a c) (u' : belowWord m b c')
    (i : matched T₁ a b) (y : matched T₁ c c') {q s : QPos M} (v : QLt q s) (w : cutHas (CutOne M) s) :
    zeroEvent M d.μ (rectangle d T₁ a b c c' j r q s) := by
  have g : UnitRail M (estimate d T₁ j a c) := law_unit d ad (entry (bank_labels d T₁).1 j) h u
  have f : UnitRail M (estimate d T₁.inv r b c') := law_unit d ad (entry (bank_labels d T₁.inv).1 r) h' u'
  have p := (g.r.has q).neg
  have t := f.r.has s
  have z := slice_typed d T₁ a j r p t
  have y' := borel_meet z e.1
  have a₁ := event_congr (rect_region d T₁ a b c c' j r q s) y' (by
    intro x
    rw [rectangle,tapeMeet_spec,and_comm]
    apply and_congr_left
    intro hx
    exact (slice_joint d T₁ a j r p t x hx).symm)
  unfold zeroEvent
  rw [a₁]
  exact ⟨y',(conull_meet d.m z e.1 e.2).symm.trans (slice_null d T₁ ad e j r h h' u u' i y v w)⟩

end IU881.Freeze.Block
