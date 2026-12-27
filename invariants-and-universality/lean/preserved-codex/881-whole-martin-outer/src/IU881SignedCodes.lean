import IU881SignedCuts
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

def finiteCut (M : Model.{u}) (s : M.obj) :=
  M.mem s (NumberCuts M) ∧ ∃ q : QPos M, M.sub s (RationalCut M q)

def asNN (M : Model.{u}) (s : M.obj) : NN M :=
  if h : finiteCut M s then ⟨s,h.1,h.2⟩ else 0

theorem asNN_v (r : NN M) : asNN M r.v = r := by
  unfold asNN
  rw [dite_eq_left (show finiteCut M r.v from ⟨r.ok,r.bound⟩)]

theorem finiteCutD (u : V A f) : D A (fun t => finiteCut M (f t)) := by
  apply D.and (u.mem (V.const _))
  have h : D A (fun t => ∃ z, M.sub (f t) (RationalCut M (qRead M z))) :=
    D.ex (dsub u.up (vRationalCutRead (V.last _)))
  exact h.congr fun t => ⟨fun ⟨z,g⟩ => ⟨_,g⟩,fun ⟨q,g⟩ => ⟨qCode q,by rwa [qRead_code]⟩⟩

theorem asNN_V (u : V A f) : V A (fun t => (asNN M (f t)).v) := by
  have h : (fun t => (asNN M (f t)).v) = fun t =>
      if finiteCut M (f t) then f t else M.empty := by
    funext t; unfold asNN; split <;> rfl
  rw [h]
  exact V.ite (finiteCutD u) u (V.const _)

def SR.code (s : SR M) := M.ordered s.pos.v s.neg.v

def asSR (M : Model.{u}) (s : M.obj) : SR M :=
  signed (asNN M (first M s)) (asNN M (IU881.second M s))

theorem asSR_code (r : SR M) : asSR M r.code = r := by
  rw [asSR,SR.code,fst_pair,snd_pair,asNN_v,asNN_v]
  exact SR.ext (signed_val _ _)

def SV (A : Ctx M Γ) (s : Γ → SR M) := V A (fun t => (s t).code)

variable {s t : Γ → SR M}

theorem SV.pos (u : SV A s) : V A (fun a => (s a).pos.v) := by
  have w := firstV u
  simp only [SR.code,fst_pair] at w
  exact w

theorem SV.neg (u : SV A s) : V A (fun a => (s a).neg.v) := by
  have w := IU881.secondV u
  simp only [SR.code,snd_pair] at w
  exact w

theorem SV.make (u : V A (fun a => (s a).pos.v)) (v : V A (fun a => (s a).neg.v)) :
    SV A s := u.ord v

theorem signedV {a b : Γ → NN M} (u : V A (fun t => (a t).v)) (v : V A (fun t => (b t).v)) :
    SV A (fun t => signed (a t) (b t)) := by
  have e : (fun t => (signed (a t) (b t)).code) = (fun t =>
      if M.sub (a t).v (b t).v then M.ordered M.empty (slackCut M (a t).v (b t).v)
      else M.ordered (slackCut M (b t).v (a t).v) M.empty) := by
    funext t; unfold signed
    by_cases h : a t ≤ b t
    · rw [dite_eq_left h,ite_eq_left (show M.sub (a t).v (b t).v from h)]; rfl
    rw [dite_eq_right h,ite_eq_right (show ¬ M.sub (a t).v (b t).v from h)]; rfl
  unfold SV
  rw [e]
  exact V.ite (dsub u v) ((V.const _).ord (slackV u v)) ((slackV v u).ord (V.const _))

theorem asSR_V (u : V A f) : SV A (fun t => asSR M (f t)) :=
  signedV (asNN_V (firstV u)) (asNN_V (IU881.secondV u))

theorem SV.up (u : SV A s) : SV A.up (fun a => s a.1) := V.up u
theorem SV.const (r : SR M) : SV A (fun _ => r) := V.const _
theorem SV.eq (u : SV A s) (v : SV A t) : D A (fun a => s a = t a) :=
  (V.eq u v).congr fun _ => ⟨fun e => by simpa only [asSR_code] using congrArg (asSR M) e,
    fun e => congrArg SR.code e⟩
theorem SV.le (u : SV A s) (v : SV A t) : D A (fun a => s a ≤ t a) :=
  dsub (vCutOp false u.pos v.neg) (vCutOp false v.pos u.neg)
theorem SV.lt (u : SV A s) (v : SV A t) : D A (fun a => s a < t a) :=
  (v.le u).neg.congr fun _ => not_le
theorem SV.opp (u : SV A s) : SV A (fun a => -s a) := u.neg.ord u.pos
theorem SV.add (u : SV A s) (v : SV A t) : SV A (fun a => s a + t a) :=
  signedV (vCutOp false u.pos v.pos) (vCutOp false u.neg v.neg)
theorem SV.sub (u : SV A s) (v : SV A t) : SV A (fun a => s a - t a) := u.add v.opp
theorem SV.mul (u : SV A s) (v : SV A t) : SV A (fun a => s a * t a) :=
  signedV (vCutOp false (vCutOp true u.pos v.pos) (vCutOp true u.neg v.neg))
    (vCutOp false (vCutOp true u.neg v.pos) (vCutOp true u.pos v.neg))

theorem SV.ite {q : Γ → Prop} (h : D A q) (u : SV A s) (v : SV A t) [DecidablePred q] :
    SV A (fun a => if q a then s a else t a) := by
  unfold SV
  simp only [apply_ite SR.code]
  exact V.ite h u v

def rad (s : SR M) := embed (root s.pos)
theorem SV.rad (u : SV A s) : SV A (fun a => Fourier.rad (s a)) :=
  (lowerRootV u.pos).ord (V.const _)

theorem embed_val (x : NN M) : (embed x).pos = x := rfl

theorem embed_mul (x y : NN M) : embed (x*y) = embed x * embed y := by
  apply SR.ext
  have e := sr_mul (embed x) (embed y)
  change _ + (0*y+x*0) = x*y+0*0+_ at e
  change x*y+_ = _ + 0
  grind only

theorem embed_add (x y : NN M) : embed (x+y) = embed x + embed y := by
  apply SR.ext
  have e := sr_add (embed x) (embed y)
  change _ + (0+0) = x+y+_ at e
  change x+y+_ = _ + 0
  grind only

theorem embed_nonneg (x : NN M) : 0 ≤ embed x := by
  change (0 : NN M) + 0 ≤ x + 0
  exact nn_mono (nn_nonneg _) _

theorem rad_nonneg (x : SR M) : 0 ≤ rad x := embed_nonneg _

theorem rad_square {x : SR M} (h : 0 ≤ x) : rad x * rad x = x := by
  rw [rad,← embed_mul,root_exact]
  apply SR.ext
  change 0+x.neg ≤ x.pos+0 at h
  change x.pos+x.neg = x.pos+0
  have := x.canon
  have := nn_nonneg x.neg
  grind only

def half (M : Model.{u}) : SR M := embed (rat (qHalf (qOne M)))
theorem two_halves (M : Model.{u}) : half M + half M = 1 := by
  rw [half,← embed_add]
  exact congrArg embed (NN.ext ((cut_add_rational _ _).trans
    (rationalCut_congr (q_half_pair _))))
end IU881.Freeze.Block.Fourier
