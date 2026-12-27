import IU881RefinementComparison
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

def singletonTag (j : N M) : Real M :=
  ⟨M.pair j.v j.v,fun t u => by
    have e : t = j.v := or_self_iff.mp ((M.pair_spec _ _ _).mp u)
    exact e.symm ▸ j.ok⟩

theorem singleton_tag (j i : N M) : bit (singletonTag j) i = 1 ↔ i = j := by
  rw [IU821FO.bit_one,singletonTag,M.pair_spec,or_self_iff]
  exact ⟨N.ext,fun e => congrArg N.v e⟩

def programBits (j : N M) (r : Real M) :=
  cut M M.omega (fun t => DecodesOne r (singletonTag j) (asN M t))

theorem program_mem (j : N M) (r : Real M) (t : M.obj) :
    M.mem t (programBits j r) ↔ M.mem t M.omega ∧ DecodesOne r (singletonTag j) (asN M t) :=
  mem_cut _ (decodesOneD (RV.const _) (RV.const _) (Num.norm (V.root M))) _

def readProgram (j : N M) (r : Real M) : Real M :=
  ⟨programBits j r,fun _ h => ((program_mem _ _ _).mp h).1⟩

theorem readProgramV (j : N M) (v : RV A y) : RV A (fun z => readProgram j (y z)) :=
  vcut (V.const _) (decodesOneD v.up (RV.const _) (Num.norm (V.last _)))

theorem read_program_bit (j i : N M) (r : Real M) :
    bit (readProgram j r) i = 1 ↔ DecodesOne r (singletonTag j) i := by
  rw [IU821FO.bit_one,readProgram,program_mem,asN_v,and_iff_right i.ok]

theorem read_program_core (n : N M) (z : Real M) (h : M.mem z.v (flipCore d n)) :
    readProgram (flipIndex d n z) (observes d z) = otherName d n z := by
  apply Real.by_mem
  intro i
  rw [← IU821FO.bit_one,← IU821FO.bit_one,read_program_bit]
  exact recognizes_readback (flip_index_core d n z h).1.2 (singleton_tag _) _

theorem read_program_one (j i : N M) :
    BTest M (fun z => bit (readProgram j z) i = 1) := by
  have c : Region M (fun z => DecodesOne z (singletonTag j) i) :=
    fun v => decodesOneD v (RV.const _) (Num.const _)
  suffices BTest M (fun z => DecodesOne z (singletonTag j) i) from
    this.of_iff fun _ => (read_program_bit _ _ _).symm
  refine ⟨c,actualBorel_open ⟨fun _ a => ((tapeSet_mem c _).mp a).1,fun z a => ?_⟩⟩
  obtain ⟨w,u,h⟩ := decodes_open ((tapeSet_real c _).mp a)
  obtain ⟨p,q,g⟩ := split_joined_word w
  obtain ⟨s,t⟩ := (g _ _).mp u
  exact ⟨lo p,fun r b => (tapeSet_real c _).mpr (h _ _ ((g _ _).mpr ⟨s.transfer b,t⟩))⟩

theorem read_program_prefix (j k : N M) (r : Real M) :
    BTest M (fun z => TapePrefix M k r (readProgram j z)) := by
  apply test_all (J:=fun i z => i < k → bit r i = bit (readProgram j z) i)
  · exact fun i v => (i.lt (Num.const _)).imp
      (((RV.const r).bit.call i).eq ((readProgramV j v).bit.call i))
  intro i
  apply (test_const M _).implies
  rcases two_bits r i with e|e
  · apply (read_program_one j i).neg.of_iff
    intro z
    rcases two_bits (readProgram j z) i with b|b <;> simp [e,b,Ne.symm nz]
  exact (read_program_one j i).of_iff fun _ => by rw [e,eq_comm]

theorem read_program_word (j w : N M) :
    BTest M (fun z => InCyl (readProgram j z) w) :=
  (read_program_prefix j (lo w) (unword w)).of_iff (fun _ =>
    ⟨(unword_cyl w).transfer,(unword_cyl w).same⟩)

end IU881.Freeze
