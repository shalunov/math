import IU4101BottomCertificates
import IU4101LookupBank

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101BottomWords IU4101BottomRecords
  IU4101BottomExtension IU4101BottomCoverage IU4101BottomFiniteCode IU4101BottomCertificates Classical
noncomputable section
namespace IU4101WitnessedExtension
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 10000000
set_option maxRecDepth 8500
local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

theorem slot_small (w : N M) : IU311Internal.Small M (slotSet w) := by
  let f (i : M.obj) := (lo (look w (asN M i))).v
  have df : V (base M) f := ((Num.const w).look (Num.norm (V.root M))).lo.v
  apply (IU311Internal.small_nat (lo w)).image df
  intro i
  rw [slot_set_iff]
  constructor
  · rintro ⟨iw,j,jl,e⟩
    refine ⟨j.v,jl,?_⟩
    unfold f
    rw [asN_v,e]
    exact congrArg N.v (asN_v (⟨i,iw⟩ : N M))
  · rintro ⟨j,jl,rfl⟩
    let k : N M := ⟨j,IU311Internal.bounded_nat (lo w) j jl⟩
    have h : asN M j = k := asN_v k
    unfold f
    rw [h]
    exact ⟨(lo (look w k)).ok,k,jl,(asN_v _).symm⟩

theorem situated_sub {d : M.obj} {w : N M} (q : Situated d w) :
    M.sub (slotSet w) d := by
  intro i iw
  obtain ⟨hn,j,jl,e⟩ := (slot_set_iff w i).mp iw
  have r : (lo (look w j)).v = i := (congrArg N.v e).trans
    (congrArg N.v (asN_v (⟨i,hn⟩ : N M)))
  exact r ▸ q j jl

theorem word_width_bound (w : N M) :
    ∃ b : N M, ∀ j : N M, j < lo w → lo (hi (look w j)) ≤ b := by
  let f (j : N M) := lo (hi (look w j))
  have inside : Inside f := graph_exists ((Num.const w).look (Num.norm (V.root M))).hi.lo
  exact ⟨stack f (lo w),fun _ hj => IU4101LookupBank.stack_traces_bound inside hj⟩

def captures (w : N M) (a x : M.obj) :=
  M.sub (slotSet w) a ∧ Allows w x

theorem captures_code {w : Γ → N M} {a x : Γ → M.obj} (dw : Num A w)
    (da : V A a) (dx : V A x) : D A (fun t => captures (w t) (a t) (x t)) :=
  (IU311Internal.dSub (slot_set_code dw) da).and (allow_code dw dx)

theorem captured_on_completion {d a x b : M.obj} {w : N M}
    (arr : IU311Internal.ArrayOn M a x) (cap : captures w a x)
    (fit : IU311Internal.Fits M d x b) : Allows w b := by
  intro j jl
  have inS : M.mem (lo (look w j)).v (slotSet w) :=
    (slot_set_iff _ _).mpr ⟨(lo (look w j)).ok,j,jl,(asN_v _).symm⟩
  have eq := IU311Internal.read_on fit.1.1 (fit.2 _
    ((arr.1 _).mpr ⟨_,cap.1 _ inS,rfl⟩))
  rw [eq]
  exact cap.2 j jl

theorem pass_captured_test {d Q a x b : M.obj} {j w : N M}
    (arr : IU311Internal.ArrayOn M a x) (cap : captures w a x)
    (cert : M.mem (cp j w).v (witnessBank d Q)) (fit : IU311Internal.Fits M d x b) :
    M.mem b (read M Q j.v) :=
  ((witness_bank_exact d Q j w).mp cert).2 b ⟨fit.1,IU311Internal.empty_sub _⟩
    (captured_on_completion arr cap fit)

/-- Preserve an existing finite mark, filling only demanded slots
    of the authentic witness cylinder with nonreserved records. -/
theorem realize_witness {P K z X d a x b : M.obj} {w : N M}
    (raw : IU311Internal.Raw M P K) (mark : RecordMark P z X d a x)
    (fit : IU311Internal.Fits M d x b) (sit : Situated d w) (follows : Allows w b) :
    ∃ c y, RecordMark P z X d c y ∧ M.sub a c ∧ M.sub x y ∧ captures w c y := by
  let extra := IU311Internal.finiteComplement M (slotSet w) a
  have sub : M.sub extra d := fun i h => situated_sub sit i ((IU311Internal.mem_finiteComplement _ _).mp h).1
  have es : IU311Internal.Small M extra := (slot_small w).subset
    (fun i h => ((IU311Internal.mem_finiteComplement _ _).mp h).1)
  obtain ⟨n,width⟩ := word_width_bound w
  obtain ⟨f,fa,fi,used,near⟩ := fill_ordinary (z:=z) (D:=X) raw es
    (IU311Internal.restrict_array sub fit.1) n (IU311Internal.finite_values mark.small mark.array)
  have dis (i) (iA : M.mem i a) : ¬ M.mem i extra := fun e =>
    ((IU311Internal.mem_finiteComplement _ _).mp e).2 iA
  obtain ⟨g,old,new⟩ := IU311Internal.plus_array mark.array fa dis
  let c := IU311Internal.plusSet M a extra
  let y := IU311Internal.plusSet M x f
  have ii (i) (ei : M.mem i (slotSet w)) : M.mem i c := by
    apply (IU311Internal.plus_mem _ _ _ _).mpr
    by_cases ia : M.mem i a
    · exact .inl ia
    · exact .inr ((IU311Internal.mem_finiteComplement _ _).mpr ⟨ei,ia⟩)
  refine ⟨c,y,⟨mark.small.union es,fun i h =>
    ((IU311Internal.plus_mem _ _ _ _).mp h).elim (mark.sub i) (sub i),g,?_,?_⟩,
    fun i hi => (IU311Internal.plus_mem _ _ _ _).mpr (.inl hi),
    fun i hi => (IU311Internal.plus_mem _ _ _ _).mpr (.inl hi),ii,?_⟩
  · intro i k ic kc eq
    rcases (IU311Internal.plus_mem _ _ _ _).mp ic with ia|ie <;>
      rcases (IU311Internal.plus_mem _ _ _ _).mp kc with ka|ke
    · exact mark.inj _ _ ia ka ((old _ ia).symm.trans (eq.trans (old _ ka)))
    · exact ((used _ ke).2 (((old _ ia).symm.trans (eq.trans (new _ ke))) ▸
        IU311Internal.values_array mark.array _ ia)).elim
    · exact ((used _ ie).2 (((old _ ka).symm.trans (eq.symm.trans (new _ ie))) ▸
        IU311Internal.values_array mark.array _ ka)).elim
    · exact fi _ _ ie ke ((new _ ie).symm.trans (eq.trans (new _ ke)))
  · intro i ic
    rcases (IU311Internal.plus_mem _ _ _ _).mp ic with ia|ie
    · exact (old _ ia).symm ▸ mark.names _ ia
    · exact (new _ ie).symm ▸ ordinary_record (used _ ie).1
  · intro j jl
    let i := lo (look w j)
    have iS : M.mem i.v (slotSet w) := (slot_set_iff _ _).mpr
      ⟨i.ok,j,jl,(asN_v i).symm⟩
    have inD := situated_sub sit _ iS
    by_cases ia : M.mem i.v a
    · have e := IU311Internal.read_on fit.1.1 (fit.2 _
        ((mark.array.1 _).mpr ⟨_,ia,rfl⟩))
      change Fits (view M (read M y i.v)) (hi (look w j))
      rw [old _ ia,← e]
      exact follows j jl
    · have ie : M.mem i.v extra := (IU311Internal.mem_finiteComplement _ _).mpr ⟨iS,ia⟩
      intro l lh
      have lh' := tll lh (width j jl)
      have eq := near _ ie l lh'
      rw [IU311Internal.read_fixed extra b _ ie] at eq
      have e : bit (view M (read M b i.v)) l = bit (view M (read M f i.v)) l := by
        obtain ⟨s,hs⟩ := (IU311Internal.real_iff _ _).mp (fit.1.2 _ inD)
        obtain ⟨t,ht⟩ := (IU311Internal.real_iff _ _).mp (fa.2 _ ie)
        rw [hs,ht] at eq
        rw [hs,ht,view_eq,view_eq]
        unfold bit
        simp only [eq]
      change bit (view M (read M y i.v)) l = _
      rw [new _ ie,← e]
      exact follows j jl l lh

open IU4101AnchoredBoard in
/-- A real stage can be witnessed by one finite signed cylinder
    in a fixed bank. The only input-dependent test is capture by
    the finite named mark; no all-completion quantifier survives. -/
theorem actual_witnessed_step {P K z X Q a x r : M.obj}
    (raw : IU311Internal.Raw M P K) (tests : IU311Internal.Tests M (tailDomain M) M.empty Q)
    (good : IU311Internal.RawGoodSections M (tailDomain M) Q P)
    (mark : RecordMark P z X (tailDomain M) a x)
    (req : PrintedRecord P z X r) (i j : N M) :
    ∃ c y w, RecordMark P z X (tailDomain M) c y ∧
      M.sub a c ∧ M.sub x y ∧ M.mem (S i).v c ∧ M.mem r (IU311Internal.Values M y) ∧
      M.mem (cp j w).v (witnessBank (tailDomain M) Q) ∧ captures w c y := by
  obtain ⟨c,y,m,ac,xy,ic,rc,force⟩ := actual_bottom_step raw good mark req i j
  let d := tailDomain M
  let t := IU311Internal.finiteComplement M d c
  have split : IU311Internal.Split M d c t := IU311Internal.complement_splits m.sub
  obtain ⟨b,hb⟩ := IU311Internal.blank_array t
  let u := IU311Internal.glue M d c y b
  have full := split.fits m.array hb.1
  have fit : IU311Internal.Fits M d y u := by
    refine ⟨full.1,fun p hp => ?_⟩
    obtain ⟨k,hk,rfl⟩ := (m.array.1 _).mp hp
    exact (full.1.1 _).mpr ⟨k,split.left _ hk,
      congrArg (M.ordered k) (IU311Internal.read_glue_left split y b k hk).symm⟩
  have dnum : M.sub d M.omega := fun k h => ((IU311Internal.mem_finiteComplement _ _).mp h).1
  obtain ⟨w,cert,allow⟩ := (actual_witness_bank dnum tests j fit.1).mp (force u fit)
  have sit := ((witness_bank_exact d Q j w).mp cert).1
  obtain ⟨f,v,mf,cf,yv,cap⟩ := realize_witness raw m fit sit allow
  exact ⟨f,v,w,mf,fun k h => cf _ (ac _ h),fun k h => yv _ (xy _ h),
    cf _ ic,covers_old_value yv rc,cert,cap⟩

open IU4101AnchoredBoard in
def WitnessedStage (P z X Q : M.obj) (i w v : N M) :=
  let a := slotSet w
  let x := markOf P z X w
  let c := slotSet v
  let y := markOf P z X v
  RecordMark P z X (tailDomain M) c y ∧ M.sub a c ∧ M.sub x y ∧
    M.mem (S i).v c ∧ M.mem (outputAt P z X i) (IU311Internal.Values M y) ∧
    ∃ b : N M, M.mem (cp i b).v (witnessBank (tailDomain M) Q) ∧ captures b c y

open IU4101AnchoredBoard in
theorem witnessed_stage_code {P z X Q : Γ → M.obj} {i w v : Γ → N M}
    (dP : V A P) (dz : V A z) (dX : V A X) (dQ : V A Q)
    (di : Num A i) (dw : Num A w) (dv : Num A v) :
    D A (fun t => WitnessedStage (P t) (z t) (X t) (Q t) (i t) (w t) (v t)) := by
  let da := slot_set_code dw
  let dx := mark_of_code dP dz dX dw
  let dc := slot_set_code dv
  let dy := mark_of_code dP dz dX dv
  apply D.and (record_mark_code dP dz dX (V.const _) dc dy)
  apply D.and (IU311Internal.dSub da dc)
  apply D.and (IU311Internal.dSub dx dy)
  apply D.and (di.s.v.mem dc)
  apply D.and (values_code dy (output_at_code dP dz dX di))
  apply D.exN
  let b := Num.norm (V.last A)
  exact ((di.up.cp b).v.mem (witness_bank_code (V.const _) dQ.up)).and (captures_code b dc.up dy.up)

open IU4101AnchoredBoard in
theorem witnessed_stage_exists {P K z X Q : M.obj} (raw : IU311Internal.Raw M P K)
    (tests : IU311Internal.Tests M (tailDomain M) M.empty Q)
    (good : IU311Internal.RawGoodSections M (tailDomain M) Q P) {w : N M}
    (h : RecordMark P z X (tailDomain M) (slotSet w) (markOf P z X w)) (i : N M) :
    ∃ v, WitnessedStage P z X Q i w v := by
  have hrecord : PrintedRecord P z X (outputAt P z X i) :=
    (output_range P z X _).mp ⟨i,((output_stream_spec P z X).2 i).symm⟩
  obtain ⟨c,y,b,k,ac,xy,cover,rng,cert,cap⟩ := actual_witnessed_step raw tests good h hrecord i i
  obtain ⟨v,s,m⟩ := encode_mark
    (fun i h => ((IU311Internal.mem_finiteComplement _ _).mp h).1) k
  refine ⟨v,?_⟩
  unfold WitnessedStage
  dsimp only
  rw [s,m]
  exact ⟨k,ac,xy,cover,rng,b,cert,cap⟩

theorem witnessed_stage_to_stage {P z X Q : M.obj} {i w v : N M}
    (h : WitnessedStage P z X Q i w v) : Stage P z X Q i w v := by
  obtain ⟨k,ac,xy,cov,rg,b,mem,cap⟩ := h
  exact ⟨k,ac,xy,cov,rg,fun x hx => pass_captured_test k.array cap mem hx⟩

end IU4101WitnessedExtension
