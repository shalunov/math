import IU862NativeLabelRoster

/-! The literal one-row section is obtained from the physical head/tail
interleave, not from an independent copy of the row-coded event. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6800000
set_option maxRecDepth 7300

theorem unflatten_read_at (x : Real M) (i : N M) :
    read M (Unflatten M x) i.v = (IU881.row M x i).v := by
  rw [at_read (unflatten_graph x) i.ok,asN_v]

theorem row_succ_interleave (x y : Real M) (i : N M) :
    IU881.row M (HeadTailInterleave x y) (S i) = IU881.row M y i := by
  apply Real.by_bit
  intro j
  have row_bit (a : Real M) (k l : N M) : bit (IU881.row M a k) l = bit a (cp k l) := by
    have v := unflatten_bit a k l
    rwa [unflatten_read_at,view_eq] at v
  rw [row_bit,row_bit,← tailTape_paired,tailRowInterleave]

theorem append_first (x : Real M) : read M (Append M 0 M.empty x.v) (0 : N M).v = x.v := by
  rw [at_read (append_graph 0 M.empty x.v) (next 0)]
  simp [AppValue]

theorem splice_one_interleave (x y : Real M) :
    Splice M 1 (Append M 0 M.empty x.v) (Unflatten M y) =
      Unflatten M (HeadTailInterleave x y) := by
  apply graphOn_eq (splice_graph _ _ _) (unflatten_graph _)
  intro a ha
  let i : N M := ⟨a,ha⟩
  have e : asN M a = i := by change asN M i.v = i; exact asN_v i
  rw [e,← at_read (splice_graph _ _ _) ha]
  change read M (Splice M 1 (Append M 0 M.empty x.v) (Unflatten M y)) i.v =
    (IU881.row M (HeadTailInterleave x y) i).v
  rcases casesN i with z | ⟨j,z⟩
  · have h01 : (0 : N M) < (1 : N M) := next 0
    rw [z,splice_read,ite_eq_left h01,append_first,firstRowInterleave]
  · have eq : plus j (1 : N M) = S j := by change plus j (S 0) = _; rw [ps,p0]
    rw [z,← eq,splice_read_tail,eq,unflatten_read_at,row_succ_interleave]

theorem headTail_eta (z : Real M) :
    HeadTailInterleave (IU881.row M z 0) (TailTape M z) = z := by
  apply Real.by_bit
  intro k
  rw [interleave_bits,HeadTailInterleaveBits]
  rcases casesN (lo k) with e | ⟨j,e⟩
  · rw [ite_eq_left e,firstRowTape_bits,FirstRowAddr,← e,cp_undo_internal]
  · rw [ite_eq_right (fun h => sn j (e.symm.trans h)),tailRowTape_bits,TailRowAddr,e,pred_s,lo_cp,hi_cp,← e,cp_undo_internal]

def PhysicalSection (M : Model.{u}) (E : M.obj) (x : Real M) :=
  TapeImage M (Section M 1 (Append M 0 M.empty x.v) E)

theorem vPhysicalSection {Γ : Type u} {A : Ctx M Γ} {E : Γ → M.obj} {x : Γ → Real M}
    (dE : V A E) (dx : RV A x) : V A (fun t => PhysicalSection M (E t) (x t)) :=
  vTapeImage (vSection (Num.const 1) (vAppend (Num.const 0) (V.const M.empty) dx.v) dE)

theorem physicalSection_iff (E : M.obj) (x y : Real M) :
    M.mem y.v (PhysicalSection M E x) ↔ M.mem (HeadTailInterleave x y).v (TapeImage M E) := by
  have cy : M.mem y.v (IU882.C M) := (C_spec _).mpr ⟨y,rfl⟩
  have cxy : M.mem (HeadTailInterleave x y).v (IU882.C M) := (C_spec _).mpr ⟨_,rfl⟩
  rw [PhysicalSection,tapeImage_spec,tapeImage_spec,view_eq,view_eq,
    and_iff_right cy,and_iff_right cxy,section_spec,and_iff_right (unflatten_raw y),splice_one_interleave]

theorem empty_raw_prefix (M : Model.{u}) : M.mem M.empty (RawSpace M (0 : N M).v) := by
  apply (rawSpace_spec _ _).mpr
  apply maps_of_graph (F:=id)
  · intro z
    exact ⟨fun e => (M.empty_spec _ e).elim,fun ⟨i,h,_⟩ => (M.empty_spec i h).elim⟩
  · exact fun i h => (M.empty_spec i h).elim

theorem physicalSection_same_head {E : M.obj} {k : N M} (g : GridDecided M E k)
    {x y : Real M} (p : TapePrefix M k x y) : PhysicalSection M E x = PhysicalSection M E y := by
  unfold PhysicalSection
  congr 1
  exact section_same_prefix_grid g (append_raw_mem (empty_raw_prefix M) x)
    (append_raw_mem (empty_raw_prefix M) y) (append_grid_of_bits p)

theorem physicalSection_clopen {E : M.obj} {k : N M} (g : GridDecided M E k) (x : Real M) :
    InternallyClopen M (PhysicalSection M E x) := by
  apply gridTape_clopen (section_grid_decided g _)
  exact append_raw_mem (empty_raw_prefix M) x

end IU862.Native.Arithmetic
end
