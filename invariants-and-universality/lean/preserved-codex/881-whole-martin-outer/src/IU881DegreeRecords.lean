import IU881TagTests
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

theorem uniformProgramV (v : Num A i) (w : RV A y) :
    RV A (fun a => readProgram (i a) (y a)) :=
  vcut (V.const _) (decodesOneD w.up (show RV A.up (fun a => singletonTag (i a.1))
    from v.up.v.pair v.up.v) (Num.norm (V.last _)))

theorem name_program (h : TLe z x) : ∃ j, readProgram j x = z := by
  obtain ⟨j,t⟩ := (least_tagged 0 x z).mp h
  refine ⟨j,Real.by_mem (fun i => ?_)⟩
  rw [← IU821FO.bit_one,← IU821FO.bit_one,read_program_bit]
  exact recognizes_readback t.1.2 (singleton_tag j) i

def degreeRecord (z : Real M) (a : N M) :=
  readTag d (readProgram (lo a) z) (hi a)

theorem degreeRecordV (w : RV A y) (v : Num A i) :
    RV A (fun t => degreeRecord d (y t) (i t)) :=
  readTagV d (uniformProgramV v.lo w) v.hi

def degreeList (z : Real M) := wordGraph M (fun a => (degreeRecord d z a).v)

theorem degreeListV (w : RV A y) : V A (fun t => degreeList d (y t)) :=
  vgraph (V.const _) (degreeRecordV d w.up (Num.norm (V.last A))).v

theorem degreeList_table (z : Real M) : wordTable M (IU882.C M) (fun a => (degreeRecord d z a).v) :=
  word_table (degreeRecordV d (RV.const z) (Num.norm (V.root M))).v
    (fun _ => (M.power_spec _ _).mpr (Real.sub _))

def columnList (z : Real M) :=
  tape (fun a => bit (degreeRecord d z (lo a)) (hi a))

theorem columnListFn (w : RV A y) :
    FnV A (fun t a => bit (degreeRecord d (y t) (lo a)) (hi a)) := by
  have j := Num.norm (V.last A)
  exact (degreeRecordV d w.up j.lo).bit.call j.hi

theorem columnListV (w : RV A y) : RV A (fun t => columnList d (y t)) :=
  (columnListFn d w).tape

theorem columnList_read (z : Real M) (a i : N M) :
    bit (columnList d z) (cp a i) = bit (degreeRecord d z a) i := by
  have e := (columnListFn d (A:=base M) (RV.const z)).internal M.empty
  rw [columnList,e.bit_tape,lo_cp,hi_cp,bit_bool]

theorem degree_recovery (p : ∃ i, follows d x i) (h : TLe (observes d x) z) :
    ∃ a : N M, IU823FO.read M (degreeList d z) a.v = x.v ∧
      ∀ i, bit (columnList d z) (cp a i) = bit x i := by
  obtain ⟨j,b⟩ := name_program h
  let a := cp j (tagOf d x)
  have t : degreeRecord d z a = x := by
    unfold degreeRecord a; rw [lo_cp,hi_cp,b,readTag_exact d p]
  refine ⟨a,((degreeList_table d z).2 a).trans (congrArg Real.v t),fun i => ?_⟩
  rw [columnList_read,t]

theorem tag_injective (p : ∃ i, follows d x i) (q : ∃ i, follows d z i)
    (e : observes d x = observes d z) (g : tagOf d x = tagOf d z) : x = z := by
  have r := readTag_exact d p
  rw [e,g,readTag_exact d q] at r
  exact r.symm
end IU881.Freeze.Block.Fourier
