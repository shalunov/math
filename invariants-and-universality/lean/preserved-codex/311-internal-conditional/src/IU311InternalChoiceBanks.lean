import IU311InternalOpenCoding

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1850000
set_option maxRecDepth 6500

theorem varying_prediction_matrix {Dms : M.obj} (Q : M.obj → M.obj → Prop)
    (dQ : D (base M).up (fun t => Q t.1 t.2)) :
    ∃ T, ∀ q : N M, ∀ x, ArrayOn M (read M Dms q.v) x → (M.atPair T q.v x ↔ Q q.v x) := by
  obtain ⟨S,hs⟩ := IU823FO.replace M.omega (f:=fun i => Boards M (read M Dms i))
    (vBoards ((V.const Dms).rd (V.root M)))
  let B := M.sUnion S
  have dQ' : D (base M).up.up (fun a => Q a.1.2 a.2) := by
    apply D.pull (B:=(base M).up.up) (r:=fun a => (a.1.2,a.2)) dQ
    intro t h
    rcases h with rfl | ⟨a,ha,rfl⟩
    · exact .inl rfl
    rcases ha with rfl | ⟨p,rfl⟩
    · exact .inr ⟨Prod.snd,.inl rfl,rfl⟩
    · exact (base M).up.up.param p
  have dt : D (base M) (fun z => ∃ i x, z = M.ordered i x ∧ Q i x) := by
    apply D.ex
    apply D.ex
    apply D.and _ dQ'
    obj311
  obtain ⟨T,hT⟩ := sep (PairBound M M.omega B) dt
  refine ⟨T,fun i x hx => ?_⟩
  change M.mem (M.ordered i.v x) T ↔ Q i.v x
  rw [hT]
  constructor
  · rintro ⟨_,j,z,hz,hr⟩
    obtain ⟨rfl,rfl⟩ := op_inj hz
    exact hr
  · intro hr
    have bound : M.mem x B :=
      (M.union_spec _ _).mpr ⟨_,(hs _).mpr ⟨i.v,i.ok,rfl⟩,(mem_boards _ _).mpr hx⟩
    exact ⟨pair_mem i.ok bound,i.v,x,rfl,hr⟩

def CandidateTestsFor (M : Model.{u}) (Dms Ns T : M.obj) (q : N M) (B : Real M) :=
  let d := read M Dms q.v
  let f := read M Ns q.v
  let G := DecodedTests M d f B
  Tests M d M.empty G ∧ ∀ x, Fits M d M.empty x → Pass M G x → M.atPair T q.v x

theorem candidateTestsFor_def (Dms Ns T : M.obj) : IU821FO.ChoiceDef M (CandidateTestsFor M Dms Ns T) := by
  intro Γ A i b hi hb
  unfold CandidateTestsFor
  let d := (V.const Dms).rd hi.v
  let f := (V.const Ns).rd hi.v
  let G := vDecodedTests d f hb
  apply D.and (dTests d (V.const _) G)
  apply D.all
  apply D.imp (dFits d.up (V.const _) (V.last A))
  apply D.imp (dPass G.up (V.last A))
  exact (hi.v.up.ord (V.last A)).mem (V.const T)

/-- Choose one actual internally indexed family of test banks, even
though its layouts differ. Only the canonical real codes of the
already-existing tests are chosen; this uses internal AD's countable
choice for reals, not choice of arbitrary sets or external witnesses. -/
theorem actual_choose_varying_tests {Dms Ns : M.obj} (ad : AD M)
    (fi : ∀ q : N M, Injects M (read M Dms q.v) (read M Ns q.v))
    (fn' : ∀ q : N M, ∀ i, M.mem i (read M Dms q.v) → M.mem (read M (read M Ns q.v) i) M.omega)
    (Q : M.obj → M.obj → Prop) (dQ : D (base M).up (fun s => Q s.1 s.2))
    (res : ∀ q : N M, Residual M (read M Dms q.v) M.empty (Q q.v)) :
    ∃ Gs, On M M.omega Gs ∧ ∀ q : N M,
      Tests M (read M Dms q.v) M.empty (read M Gs q.v) ∧
      ∀ x, Fits M (read M Dms q.v) M.empty x → Pass M (read M Gs q.v) x → Q q.v x := by
  obtain ⟨T,exactT⟩ := varying_prediction_matrix Q dQ
  have hex (q : N M) : ∃ B : Real M, CandidateTestsFor M Dms Ns T q B := by
    obtain ⟨G,tg,gu⟩ := res q
    obtain ⟨B,bd,exactG⟩ := encode_internal_open_tests (fi q) (fn' q) tg
    refine ⟨B,bd,fun x hx pass => (exactT q x hx.1).mpr (gu x hx ?_)⟩
    exact fun j => (exactG x hx.1 j).mp (pass j)
  obtain ⟨S,chosen⟩ := IU821FO.real_choice ad (candidateTestsFor_def Dms Ns T) hex
  let q := Num.norm (V.root M)
  have dd := (V.const Dms).rd q.v
  have ff := (V.const Ns).rd q.v
  have bank : V (base M) (fun i =>
      DecodedTests M (read M Dms (asN M i).v) (read M Ns (asN M i).v) (IU821FO.entry M S (asN M i))) :=
    vDecodedTests dd ff (IU821FO.entryD (V.const S) q)
  obtain ⟨Gs,go,ge⟩ := map_exists M.omega bank
  refine ⟨Gs,go,fun q => ?_⟩
  rw [ge _ q.ok,asN_v]
  exact ⟨(chosen q).1,fun x hx hp => (exactT q x hx.1).mp ((chosen q).2 x hx hp)⟩

end IU311Internal

#print axioms IU311Internal.actual_choose_varying_tests
