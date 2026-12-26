import IU862NativeOpenContent

/-! Physical bounded nonnegative lower cuts: unions are suprema and
the rounded intersection is the infimum. The carrier and comparison
are objects of the same membership model. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4400000
set_option maxRecDepth 5900

def BeforeCut (M : Model.{u}) (lt a b : M.obj) := M.mem (M.ordered a b) lt

def LowerCut (M : Model.{u}) (Q lt L : M.obj) :=
  M.sub L Q ∧
    (∀ a b, M.mem a Q → M.mem b L → BeforeCut M lt a b → M.mem a L) ∧
    ∀ a, M.mem a L → ∃ b, M.mem b L ∧ BeforeCut M lt a b

variable {Γ : Type u} {A : Ctx M Γ}

theorem dBeforeCut {lt a b : Γ → M.obj} (dl : V A lt) (da : V A a) (db : V A b) :
    D A (fun t => BeforeCut M (lt t) (a t) (b t)) :=
  (da.ord db).mem dl

theorem dLowerCut (Q lt : M.obj) {L : Γ → M.obj} (dL : V A L) :
    D A (fun t => LowerCut M Q lt (L t)) := by
  apply D.and (dSub dL (V.const Q))
  apply D.and
  · apply D.all
    apply D.all
    let a := (V.last A).up
    let b := V.last A.up
    exact (a.mem (V.const Q)).imp ((b.mem dL.up.up).imp
        ((dBeforeCut (V.const lt) a b).imp (a.mem dL.up.up)))
  · apply D.all
    let a := V.last A
    apply D.imp (a.mem dL.up)
    apply D.ex
    let b := V.last A.up
    exact (b.mem dL.up.up).and (dBeforeCut (V.const lt) a.up b)

def CutCarrier (M : Model.{u}) (Q lt : M.obj) := collect M (LowerCut M Q lt)

theorem cutCarrier_spec (Q lt L : M.obj) : M.mem L (CutCarrier M Q lt) ↔ LowerCut M Q lt L := by
  apply collect_spec
  obtain ⟨B,h⟩ := sep (M.power Q) (dLowerCut Q lt (V.root M))
  exact ⟨B,fun z => (h z).trans ⟨And.right,fun q => ⟨(M.power_spec _ _).mpr q.1,q⟩⟩⟩

theorem lowerCut_union {Q lt G : M.obj}
    (h : ∀ k : N M, M.mem (read M G k.v) (CutCarrier M Q lt)) :
    M.mem (UnionValues M G) (CutCarrier M Q lt) := by
  apply (cutCarrier_spec _ _ _).mpr
  have l (k : N M) := (cutCarrier_spec _ _ _).mp (h k)
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨k,a⟩ := (unionValues_spec _ _).mp hx
    exact (l k).1 x a
  · intro a b qa ub ab
    obtain ⟨k,e⟩ := (unionValues_spec _ _).mp ub
    exact (unionValues_spec _ _).mpr ⟨k,(l k).2.1 _ _ qa e ab⟩
  · intro a ua
    obtain ⟨k,e⟩ := (unionValues_spec _ _).mp ua
    obtain ⟨b,h,g⟩ := (l k).2.2 _ e
    exact ⟨b,(unionValues_spec _ _).mpr ⟨k,h⟩,g⟩

theorem bounded_cuts_supremum {Q lt G : M.obj}
    (h : ∀ k : N M, M.mem (read M G k.v) (CutCarrier M Q lt)) :
    CutSup M (CutCarrier M Q lt) G (UnionValues M G) :=
  cutSup_of_union (lowerCut_union h)

structure DenseCutOrder (M : Model.{u}) (Q lt : M.obj) : Prop where
  trans_rel : ∀ a b c, M.mem a Q → M.mem b Q → M.mem c Q →
    BeforeCut M lt a b → BeforeCut M lt b c → BeforeCut M lt a c
  dense_rel : ∀ a b, M.mem a Q → M.mem b Q → BeforeCut M lt a b →
    ∃ c, M.mem c Q ∧ BeforeCut M lt a c ∧ BeforeCut M lt c b

def RoundedInf (M : Model.{u}) (Q lt G : M.obj) :=
  collect M fun a => M.mem a Q ∧
    ∃ r, M.mem r Q ∧ BeforeCut M lt a r ∧ ∀ k : N M, M.mem r (read M G k.v)

theorem roundedInf_spec (Q lt G a : M.obj) : M.mem a (RoundedInf M Q lt G) ↔ M.mem a Q ∧
    ∃ r, M.mem r Q ∧ BeforeCut M lt a r ∧ ∀ k : N M, M.mem r (read M G k.v) := by
  apply collect_spec
  apply sep Q
  apply D.ex
  let r := V.last (base M)
  apply D.and (r.mem (V.const Q))
  apply D.and (dBeforeCut (V.const lt) (V.root M).up r)
  apply D.allN
  let k := Num.norm (V.last (base M).up)
  exact r.up.mem ((V.const G).rd k.v)

theorem bounded_cuts_infimum {Q lt G : M.obj} (d : DenseCutOrder M Q lt)
    (h : ∀ k : N M, M.mem (read M G k.v) (CutCarrier M Q lt)) :
    CutInf M (CutCarrier M Q lt) G (RoundedInf M Q lt G) := by
  have l (k : N M) := (cutCarrier_spec _ _ _).mp (h k)
  refine ⟨(cutCarrier_spec _ _ _).mpr ?_,?_,?_⟩
  · refine ⟨fun x e => ((roundedInf_spec _ _ _ _).mp e).1,?_,?_⟩
    · intro a b qa hb ab
      obtain ⟨qb,r,qr,br,all⟩ := (roundedInf_spec _ _ _ _).mp hb
      exact (roundedInf_spec _ _ _ _).mpr ⟨qa,r,qr,d.trans_rel _ _ _ qa qb qr ab br,all⟩
    · intro a ea
      obtain ⟨qa,b,qb,ab,all⟩ := (roundedInf_spec _ _ _ _).mp ea
      obtain ⟨c,qc,ac,cb⟩ := d.dense_rel _ _ qa qb ab
      exact ⟨c,(roundedInf_spec _ _ _ _).mpr ⟨qc,b,qb,cb,all⟩,ac⟩
  · intro k a ea
    obtain ⟨qa,b,_,ab,all⟩ := (roundedInf_spec _ _ _ _).mp ea
    exact (l k).2.1 a b qa (all k) ab
  · intro c hc all a ea
    have cc := (cutCarrier_spec _ _ _).mp hc
    obtain ⟨b,cb,ab⟩ := cc.2.2 a ea
    exact (roundedInf_spec _ _ _ _).mpr ⟨cc.1 a ea,b,cc.1 b cb,ab,fun k => all k b cb⟩

theorem open_mass_forced_on_cuts {Borel Q lt μ v E : M.obj} (sub : M.sub E (C M))
    (o : TapeOpen M (fun x => M.mem x.v E)) (hE : M.mem E Borel)
    (cb : M.sub (ClopenSpace M) Borel)
    (below : MeasureBelow M Borel (CutCarrier M Q lt) μ)
    (ext : ExtendsClopen M μ v)
    (mv : Maps M (ClopenSpace M) (CutCarrier M Q lt) v) :
    read M μ E = CanonicalOpenMass M v E := by
  apply open_mass_forced sub o hE cb below ext
  apply lowerCut_union
  intro k
  rw [values_read]
  exact mv.2 _ ((clopenSpace_spec _).mpr (openTileBank_clopen E k))

theorem compact_section_rounded_inf {T zero add g Borel Q lt μ K O p : M.obj}
    {n : N M} (hp : M.mem p (RawSpace M n.v))
    (closed : CodedClosedRows M K O) (sub : M.sub K (RawSpace M M.omega))
    (clopen_borel : M.sub (ClopenSpace M) Borel)
    (section_borel : M.mem (TapeImage M (Section M n p K)) Borel)
    (above : MeasureAbove M Borel (CutCarrier M Q lt) μ)
    (ext : ExtendsClopen M μ (ClopenLaw M T zero add g))
    (d : DenseCutOrder M Q lt)
    (m : Maps M (ClopenSpace M) (CutCarrier M Q lt) (ClopenLaw M T zero add g)) :
    read M μ (TapeImage M (Section M n p K)) =
      RoundedInf M Q lt (Values M (ClopenLaw M T zero add g) (TapeSectionBank M n p K)) := by
  apply cutInf_unique (compact_section_forced_from_clopen hp closed sub clopen_borel section_borel above ext)
  apply bounded_cuts_infimum d
  intro k
  rw [values_read]
  exact m.2 _ ((clopenSpace_spec _).mpr (tapeSectionBank_clopen hp K k))

end IU862.Native.Iteration.Raw
end
