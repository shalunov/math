import IU881InternalComplex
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

def FC.code (z : FC M) := M.ordered z.re.code z.im.code
def asFC (M : Model.{u}) (s : M.obj) : FC M :=
  ⟨asSR M (first M s),asSR M (IU881.second M s)⟩

theorem asFC_code (z : FC M) : asFC M z.code = z := by
  rw [asFC,FC.code,fst_pair,snd_pair,asSR_code,asSR_code]

def CV (A : Ctx M Γ) (u : Γ → FC M) := V A (fun t => (u t).code)

variable {r s : Γ → FC M}

theorem CV.re (u : CV A r) : SV A (fun t => (r t).re) := by
  have h := firstV u
  simp only [FC.code,fst_pair] at h
  exact h
theorem CV.im (u : CV A r) : SV A (fun t => (r t).im) := by
  have h := IU881.secondV u
  simp only [FC.code,snd_pair] at h
  exact h
theorem CV.make (u : SV A (fun a => (s a).re)) (v : SV A (fun a => (s a).im)) :
    CV A s := V.ord u v
theorem asFC_V (u : V A f) : CV A (fun a => asFC M (f a)) :=
  V.ord (asSR_V (firstV u)) (asSR_V (IU881.secondV u))

theorem CV.up (u : CV A r) : CV A.up (fun a => r a.1) := V.up u
theorem CV.const (v : FC M) : CV A (fun _ => v) := V.const _
theorem CV.eq (u : CV A r) (v : CV A s) : D A (fun a => r a = s a) :=
  (V.eq u v).congr fun _ => ⟨fun e => by simpa only [asFC_code] using congrArg (asFC M) e,
    fun e => congrArg FC.code e⟩
theorem CV.ite {q : Γ → Prop} (h : D A q) (u : CV A r) (v : CV A s) [DecidablePred q] :
    CV A (fun a => if q a then r a else s a) := by
  unfold CV
  simp only [apply_ite FC.code]
  exact V.ite h u v
theorem CV.opp (u : CV A r) : CV A (fun a => -r a) := V.ord u.re.opp u.im.opp
theorem CV.add (u : CV A r) (v : CV A s) : CV A (fun a => r a + s a) :=
  V.ord (u.re.add v.re) (u.im.add v.im)
theorem CV.sub (u : CV A r) (v : CV A s) : CV A (fun a => r a - s a) := u.add v.opp
theorem CV.mul (u : CV A r) (v : CV A s) : CV A (fun a => r a * s a) :=
  V.ord ((u.re.mul v.re).sub (u.im.mul v.im)) ((u.im.mul v.re).add (u.re.mul v.im))
theorem CV.conj (u : CV A r) : CV A (fun a => cnj (r a)) := V.ord u.re u.im.opp
theorem CV.square (u : CV A r) : SV A (fun a => sq (r a)) :=
  (u.re.mul u.re).add (u.im.mul u.im)
theorem CV.bisector (u : CV A r) : CV A (fun a => bisect (r a)) :=
  V.ord (((SV.const 1).add u.re).mul (SV.const _)).rad
    (((SV.const 1).sub u.re).mul (SV.const _)).rad
theorem SV.inc {s : Γ → SR M} (h : SV A s) : CV A (fun a => Fourier.inc (s a)) :=
  V.ord h (SV.const _)

def entry (M : Model.{u}) (T : M.obj) (i : N M) := asFC M (IU823FO.read M T i.v)
theorem entryV (u : V A f) (v : Num A i) : CV A (fun a => entry M (f a) (i a)) :=
  asFC_V (u.rd v.v)

theorem fc_table {u : N M → FC M} (h : CV (base M) (fun z => u (asN M z))) :
    ∃ T, ∀ i, entry M T i = u i := by
  obtain ⟨T,b⟩ := replace M.omega ((V.root M).ord h)
  refine ⟨T,fun i => ?_⟩
  have e : IU823FO.read M T i.v = (u i).code := by
    apply pick_spec (p:=M.atPair T i.v)
    · exact (b _).mpr ⟨i.v,i.ok,by simp only [asN_v]⟩
    intro y hy
    obtain ⟨x,_,eq⟩ := (b _).mp hy
    obtain ⟨rfl,v⟩ := op_inj (M:=M) eq
    simpa only [asN_v] using v
  rw [entry,e,asFC_code]
end IU881.Freeze.Block.Fourier
