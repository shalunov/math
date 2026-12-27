import S852Threshold
open IU16410 IU823FO IU821FO IU852FO Classical
open IU851 (UnitValue Adds BorelProb Fair C mem_cup mem_compl mem_meet mem_pre)
noncomputable section
namespace IU852FO.Sampler
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3900
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y : Γ → Real M} {i j : Γ → N M} {f g : Γ → M.obj}
local infixl:70 " ⊗ " => prod
local infixl:65 " ⊞ " => plus
variable {X Y Z T μ coin : M.obj} {a b c d e n m k : N M}

/-- A cumulative endpoint is the exact value of an initial segment
of the length-n lexicographic ordering, even at a nonstandard n. -/
def endpoint (M : Model.{u}) (μ : M.obj) (n k : N M) :=
  read M μ (event (segment n k))

theorem endD (μ : M.obj) (v : Num A i) (u : Num A j) :
    V A (fun a => endpoint M μ (i a) (j a)) := by
  let F := fun t : N M => segment (lo t) (hi t)
  have d : ChoiceDef M F := fun t x => (numD x t.lo).lt t.hi
  apply V.rd (V.const μ)
  simpa only [F,lo_cp,hi_cp] using eventD d (v.cp u)

theorem end_unit (p : BorelProb M μ) (n k : N M) : UnitValue M (endpoint M μ n k) :=
  p.values _ (segB _ _)
theorem end_even (μ : M.obj) (n k : N M) :
    endpoint M μ (S n) (ev k) = endpoint M μ n k := by
  have e : segment (S n) (ev k) = segment n k := funext fun r => propext (less_even _ _ _)
  unfold endpoint; rw [e]
theorem end_zero (p : BorelProb M μ) (n : N M) : endpoint M μ n 0 = M.empty := by
  have e : event (segment n 0) = M.empty := M.ext _ _ fun z =>
    iff_of_false (fun t => lt0 _ ((mem_event (segR n 0) z).mp t).2) (M.empty_spec _)
  rw [endpoint,e,p.zero]
theorem end_top (p : BorelProb M μ) (u : pow n ≤ k) : endpoint M μ n k = M.one := by
  have e : event (segment n k) = C M := M.ext _ _ fun z =>
    (mem_event (segR n k) z).trans (and_iff_left (tll (num_lt _ _) u))
  rw [endpoint,e,p.one]

def Test (M : Model.{u}) (μ : M.obj) (r : Real M) (n k : N M) :=
  cut M (endpoint M μ n k) r

theorem nested (p : BorelProb M μ) (r : Real M) (l : a ≤ b)
    (t : Test M μ r n a) : Test M μ r n b := by
  have h {i j : N M} (u : IU851.Below M (endpoint M μ n a) i j) :
      IU851.Below M (endpoint M μ n b) i j :=
    lower_mono p (segR n a) (segR n b) (segB _ _) (segB _ _) (fun _ z => tll z l) u
  rcases t with e|⟨i,v⟩
  · left
    apply exact_cut (end_unit p _ _) (.inr (.inl rfl))
    intro i j _
    exact ⟨fun z => .inl ⟨rfl,below_lt (end_unit p _ _) z⟩,fun z => h (by rwa [e])⟩
  exact .inr ⟨i,h v⟩

/-- Take the left child exactly below the split. The endpoint 1
is included in the last occupied interval. -/
def digit (M : Model.{u}) (μ : M.obj) (r : Real M) (n k : N M) : N M :=
  if Test M μ r (S n) (S (ev k)) then 0 else 1
def step (M : Model.{u}) (μ : M.obj) (r : Real M) (n k : N M) :=
  ev k ⊞ digit M μ r n k
def state (M : Model.{u}) (μ : M.obj) (r : Real M) := iter 0 (step M μ r)
def bits (M : Model.{u}) (μ : M.obj) (r : Real M) (n : N M) :=
  digit M μ r n (state M μ r n)
def output (M : Model.{u}) (μ : M.obj) (r : Real M) := tape (bits M μ r)

theorem digitD (μ : M.obj) (v : RV A x) (u : Num A i) (w : Num A j) :
    Num A (fun a => digit M μ (x a) (i a) (j a)) :=
  Num.cond (cutD (endD μ u.s (w.add w).s) v) (Num.const _) (Num.const _)
theorem stepD (μ : M.obj) (v : RV A x) (u : Num A i) (w : Num A j) :
    Num A (fun a => step M μ (x a) (i a) (j a)) :=
  (w.add w).add (digitD _ v u w)
theorem stateD (μ : M.obj) (v : RV A x) (u : Num A i) :
    Num A (fun a => state M μ (x a) (i a)) := by
  unfold state
  apply Num.iter (Num.const _) u
  exact stepD _ v.up.up (Num.norm (V.last A)).up (Num.norm (V.last A.up))
theorem bitsD (μ : M.obj) (v : RV A x) : FnV A (fun a => bits M μ (x a)) := by
  let i := Num.norm (V.last A)
  exact digitD μ v.up i (stateD μ v.up i)
theorem outputD (μ : M.obj) (v : RV A x) : RV A (fun a => output M μ (x a)) :=
  (bitsD μ v).tape

theorem output_bit (μ : M.obj) (r : Real M) (n : N M) :
    bit (output M μ r) n = bits M μ r n := by
  have b : Inside (bits M μ r) := (bitsD μ (RV.const (A:=base M) r)).internal M.empty
  rw [output,b.bit_tape,bits,digit]
  split <;> simp

theorem trajectory (μ : M.obj) (r : Real M) (n : N M) :
    num (output M μ r) n = state M μ r n := by
  have d : Step (step M μ r) := fun i j => stepD μ (RV.const r) i j
  apply D.ind (r:=fun i => num (output M μ r) i = state M μ r i) _ _ _ n
  · let u := Num.norm (V.root M)
    exact (numD (RV.const _) u).eq (stateD μ (RV.const _) u)
  · rw [num0,state,iter_zero _ d]
  intro i ih
  rw [numS,ih,output_bit]
  exact (iter_succ 0 d i).symm

def Realizes (M : Model.{u}) (μ s : M.obj) :=
  IU851.Into M (C M) (C M) s ∧ ∀ r : Real M, read M s r.v = (output M μ r).v
theorem graph (M : Model.{u}) (μ : M.obj) : ∃ s : M.obj, Realizes M μ s := by
  let F := fun z => (output M μ (view M z)).v
  have t : V (base M) F := (outputD μ (RV.view (V.root M))).v
  obtain ⟨s,e⟩ := replace (C M) ((V.root M).ord t)
  have r (z) (l : M.mem z (C M)) : read M s z = F z :=
    IU851.graph_read (P:=fun z => M.mem z (C M)) (g:=F) e l rfl
  refine ⟨s,⟨fun z => (e z).trans ?_,fun z l => ?_⟩,fun a => ?_⟩
  · exact exists_congr fun z => and_congr_right fun l => by rw [r z l]
  · rw [r _ l]; exact (M.power_spec _ _).mpr (output M μ (view M z)).sub
  rw [r _ ((M.power_spec _ _).mpr a.sub)]; unfold F; rw [view_eq]
end IU852FO.Sampler
