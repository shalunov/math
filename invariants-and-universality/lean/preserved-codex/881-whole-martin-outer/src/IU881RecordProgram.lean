import IU881TicketTable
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
open IU823FO.Machine

theorem programTableV (n : Num A i) (p : V A f) :
    D A (fun t => Program M (i t) (f t)) := by
  apply D.and
  · apply D.all
    have z := V.last A
    apply D.imp (z.mem p.up)
    apply D.exN; apply D.exN
    have u := (Num.norm (V.last A.up)).up
    have v := Num.norm (V.last A.up.up)
    exact (u.lt n.up.up.up).and (z.up.up.eq (u.v.ord v.v))
  apply D.allN
  have u := Num.norm (V.last A)
  apply D.imp (u.lt n.up)
  apply D.exN
  have v := Num.norm (V.last A.up)
  apply D.and ((u.up.v.ord v.v).mem p.up.up)
  apply D.all
  have z := V.last A.up.up
  exact ((u.up.up.v.ord z).mem p.up.up.up).imp (z.eq v.up.v)

def childRun (r s : Real M) (j : N M) :=
  ∃ (n k : N M) (P F : M.obj), j = cp n (cp k (IU863.pack M P n)) ∧ k < n ∧
    Program M n P ∧ Execution (bit r) n P F ∧ bit s = Machine.entry M F k

theorem registerCodeD (p : V A f) (n : Num A i) :
    Num A (fun t => IU863.pack M (f t) (i t)) :=
  Num.iter (s:=fun t i j => cp j (val M (f t) i)) (Num.const 0) n
    ((Num.norm (V.last _)).cp (Num.val p.up.up (Num.norm (V.last _)).up))

theorem outCodeD (v : RV A y) (f₁ : V A f) (u : Num A i) :
    D A (fun t => bit (y t) = Machine.entry M (f t) (i t)) := by
  apply D.fnEq
  exact (v.up.bit.call (Num.norm (V.last _))).eq
    (Num.val (f₁.up.rd u.up.v) (Num.norm (V.last _)))

theorem fullCodeD {r : Γ → N M} {v : Γ → Real M} (w : RV A y) (s : RV A v)
    (u : Num A i) (n : Num A j) (k : Num A r) (p : V A f) (q : V A g) :
    D A (fun t => i t = cp (j t) (cp (r t) (IU863.pack M (f t) (j t))) ∧ r t < j t ∧
      Program M (j t) (f t) ∧ Execution (bit (y t)) (j t) (f t) (g t) ∧
      bit (v t) = Machine.entry M (g t) (r t)) :=
  (u.eq (n.cp (k.cp (registerCodeD p n)))).and ((k.lt n).and
    ((programTableV n p).and ((IU222FO.definable_execution w.bit n p q).and (outCodeD s q k))))

theorem childRunV {v : Γ → Real M} (w : RV A y) (r : RV A v) (u : Num A i) :
    D A (fun t => childRun (y t) (v t) (i t)) := by
  unfold childRun
  apply D.exN; apply D.exN; apply D.ex; apply D.ex
  have n := (Num.norm (V.last A)).up.up.up
  have k := (Num.norm (V.last A.up)).up.up
  have p := (V.last A.up.up).up
  have f := V.last A.up.up.up
  exact fullCodeD w.up.up.up.up r.up.up.up.up u.up.up.up.up n k p f

def readoutCode (r s : Real M) := IU821FO.minim (childRun r s)

theorem readoutCodeV {v : Γ → Real M} (w : RV A y) (r : RV A v) :
    Num A (fun t => readoutCode (y t) (v t)) :=
  IU821FO.minD (P:=fun t => childRun (y t) (v t))
    (childRunV w.up r.up (Num.norm (V.last _)))

theorem readout_correct (g : TLe z x) :
    Machine.Smallest (childRun x z) (readoutCode x z) := by
  obtain ⟨_,n,k,P,F,_,e⟩ := (Machine.degree_order_iff _ _).mp g
  exact IU821FO.min_spec (P:=childRun x z) (fun i => childRunV (RV.const _) (RV.const _) i)
    ⟨_,n,k,P,F,rfl,e⟩

theorem childRun_output (r : childRun x z a) (i : N M) :
    IU863.Result (bit x) a i (bit z i) := by
  obtain ⟨n,k,P,F,e,h,t,g,u⟩ := r
  exact ⟨n,k,P,F,e,h,t,g,congrFun u i⟩

theorem sound_live (t : soundInput d x) :
    Machine.Smallest (fun i => live M d.G d.B i x) (firstLive M d.G d.B x) := by
  have p : IU821FO.Region M (fun x => ∃ i, live M d.G d.B i x) :=
    tape_ex (F:=live M d.G d.B) (fun i w => liveD' _ _ i w)
  exact firstLive_spec ((tapeSet_real p x).mp t.1)

theorem sound_transition (s : soundInput d x) (t : soundInput d z)
    (g : degree (join d.p x) = degree (join d.p z)) :
    degree (observes d x) = degree (observes d z) := by
  have y := (sound_live d s).1
  have w := (sound_live d t).1
  unfold observes; rw [observation_degree d.e y,observation_degree d.e w]
  exact d.e.2.2.1 _ _ _ _ y w g

theorem sound_excludes (t : soundInput d x) : ¬TLe d.p (observes d x) := by
  unfold observes; rw [observation_first (sound_live d t)]
  exact d.e.2.2.2.2 _ _ (sound_live d t).1
end IU881.Freeze.Block.Fourier
