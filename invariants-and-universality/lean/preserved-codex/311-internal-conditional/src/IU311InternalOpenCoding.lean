import IU311InternalFamilyRaw

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1650000
set_option maxRecDepth 6500

variable {d f : M.obj}

/-- A basic box contained in U and still containing the prescribed point.
The local finite patch need not have been specified canonically. -/
theorem codedPatch_at_point {U x : M.obj} (fi : Injects M d f)
    (toN : ∀ i, M.mem i d → M.mem (read M f i) M.omega)
    (op : OpenRel M d M.empty U) (hx : Fits M d M.empty x) (xu : M.mem x U) :
    ∃ code : N M, M.mem x (codedPatch M d f code) ∧
      ∀ y, Fits M d M.empty y → M.mem y (codedPatch M d f code) → M.mem y U := by
  obtain ⟨s,hs,sd,l,force⟩ := op x hx xu
  obtain ⟨n,p,rp⟩ := finite_roster hs
  let w := patchCodeFrom M f p x n l
  have len : lo w = n := lo_tab _ _
  have ri (i : N M) (hi : i < n) := sd _ ((rp.range _).mpr ⟨i.v,hi,rfl⟩)
  have sl (i : N M) (hi : i < n) : codedSlot M d f w i = read M p i.v := by
    unfold codedSlot
    rw [patchCodeFrom_at _ _ _ hi,lo_cp]
    exact slotInverse_value fi (ri i hi) (toN _ (ri i hi))
  refine ⟨w,(codedPatch_iff hx.1).mpr (fun i ih => ?_),fun y hy h => ?_⟩
  · have hi : i < n := len ▸ ih
    rw [sl i hi,patchCodeFrom_at _ _ _ hi,lo_cp,hi_cp]
    exact ⟨ri i hi,(congrArg N.v (asN_v (⟨_,toN _ (ri i hi)⟩ : N M))).symm,IU821FO.own _ _⟩
  · apply force y hy
    intro k ks j jl
    obtain ⟨r,hnr,e⟩ := (rp.range k).mp ks
    let i : N M := ⟨r,bounded_nat n _ hnr⟩
    have inW : i < lo w := len.symm ▸ hnr
    have z := ((codedPatch_iff hy.1).mp h i inW).2.2
    rw [sl i hnr,patchCodeFrom_at _ _ _ hnr,hi_cp] at z
    change read M p i.v = k at e
    rw [e] at z
    have bits := IU821FO.agreeCyl z j jl
    exact (view_mem (hx.1.2 k (sd _ ks)) j).symm.trans
      (Iff.trans (by rw [bits]) (view_mem (hy.1.2 k (sd _ ks)) j))

def DecodedOpen (M : Model.{u}) (d f : M.obj) (B : Real M) (j : N M) :=
  cut M (Boards M d) (fun x => ∃ k : N M, M.mem (cp j k).v B.v ∧
    M.mem x (codedPatch M d f k))

def DecodedTests (M : Model.{u}) (d f : M.obj) (B : Real M) :=
  tab M M.omega fun k => DecodedOpen M d f B (asN M k)

variable {Γ : Type u} {A : Ctx M Γ}

theorem dDecodedMembership {d f x : Γ → M.obj} {B : Γ → Real M} {j : Γ → N M}
    (hd : V A d) (hf : V A f) (hx : V A x) (hB : RV A B) (hj : Num A j) :
    D A (fun t => ∃ k : N M, M.mem (cp (j t) k).v (B t).v ∧ M.mem (x t) (codedPatch M (d t) (f t) k)) := by
  apply D.exN
  let i := Num.norm (V.last A)
  exact ((hj.up.cp i).v.mem hB.v.up).and (hx.up.mem (vCodedPatchAll hd.up hf.up i))

theorem vDecodedOpen {d f : Γ → M.obj} {B : Γ → Real M} {j : Γ → N M}
    (hd : V A d) (hf : V A f) (hB : RV A B) (hj : Num A j) :
    V A (fun t => DecodedOpen M (d t) (f t) (B t) (j t)) :=
  vCut (vBoards hd) (dDecodedMembership hd.up hf.up (V.last A) hB.up hj.up)

theorem vDecodedTests {d f : Γ → M.obj} {B : Γ → Real M}
    (hd : V A d) (hf : V A f) (hB : RV A B) :
    V A (fun t => DecodedTests M (d t) (f t) (B t)) :=
  vTab (V.const M.omega) (vDecodedOpen hd.up hf.up hB.up (Num.norm (V.last A)))

theorem decodedOpen_iff {B : Real M} {j : N M} {x : M.obj} (hx : ArrayOn M d x) :
    M.mem x (DecodedOpen M d f B j) ↔ ∃ k : N M, M.mem (cp j k).v B.v ∧ M.mem x (codedPatch M d f k) :=
  (mem_cut _ (dDecodedMembership (V.const d) (V.const f) (V.root M) (RV.const B) (Num.const j)) _).trans
    (and_iff_right ((mem_boards _ _).mpr hx))

theorem decodedTests_read (B : Real M) (j : N M) :
    read M (DecodedTests M d f B) j.v = DecodedOpen M d f B j := by
  have e := (tab_spec M.omega
    (vDecodedOpen (V.const d) (V.const f) (RV.const B) (Num.norm (V.root M)))).2 j.v j.ok
  rwa [asN_v] at e

theorem decodedTests_on (B : Real M) : On M M.omega (DecodedTests M d f B) :=
  (tab_spec M.omega (vDecodedOpen (V.const d) (V.const f) (RV.const B) (Num.norm (V.root M)))).1

def BoxIn (M : Model.{u}) (d f U : M.obj) (k : N M) :=
  ∀ x, Fits M d M.empty x → M.mem x (codedPatch M d f k) → M.mem x U

theorem dBoxIn {d f U : Γ → M.obj} {k : Γ → N M}
    (hd : V A d) (hf : V A f) (hU : V A U) (hk : Num A k) :
    D A (fun s => BoxIn M (d s) (f s) (U s) (k s)) := by
  apply D.all
  exact (dFits hd.up (V.const _) (V.last A)).imp
    (((V.last A).mem (vCodedPatchAll hd.up hf.up hk.up)).imp ((V.last A).mem hU.up))

/-- A single actual internal real records every basic box whose
points fit each open test; the decoded bank has precisely the same
membership on literal boards. -/
theorem encode_internal_open_tests {G : M.obj}
    (fi : Injects M d f) (toN : ∀ i, M.mem i d → M.mem (read M f i) M.omega)
    (hG : Tests M d M.empty G) :
    ∃ B : Real M, Tests M d M.empty (DecodedTests M d f B) ∧
      ∀ x, ArrayOn M d x → ∀ j : N M,
        M.mem x (read M (DecodedTests M d f B) j.v) ↔ M.mem x (read M G j.v) := by
  let k := Num.norm (V.root M)
  obtain ⟨B,hB⟩ := sep M.omega (dBoxIn (V.const d) (V.const f) ((V.const G).rd k.lo.v) k.hi)
  let r : Real M := ⟨B,fun z hz => ((hB z).mp hz).1⟩
  have exactBox (j k : N M) : M.mem (cp j k).v r.v ↔ BoxIn M d f (read M G j.v) k := by
    change M.mem (cp j k).v B ↔ _
    rw [hB,asN_v,lo_cp,hi_cp,and_iff_right (cp j k).ok]
  have ex (x) (hx : ArrayOn M d x) (j : N M) :
      M.mem x (read M (DecodedTests M d f r) j.v) ↔ M.mem x (read M G j.v) := by
    rw [decodedTests_read,decodedOpen_iff hx]
    refine ⟨fun ⟨k,b,is⟩ => (exactBox j k).mp b x ⟨hx,empty_sub _⟩ is,fun e => ?_⟩
    obtain ⟨k,hit,inside⟩ := codedPatch_at_point fi toN (hG.2 j).1 ⟨hx,empty_sub _⟩ e
    exact ⟨k,(exactBox j k).mpr inside,hit⟩
  refine ⟨r,⟨decodedTests_on r,fun j => ⟨?_,?_⟩⟩,ex⟩
  · intro x hx h
    obtain ⟨a,ha,sub,n,go⟩ := (hG.2 j).1 x hx ((ex x hx.1 j).mp h)
    exact ⟨a,ha,sub,n,fun y hy c => (ex y hy.1 j).mpr (go y hy c)⟩
  · intro x hx a ha sub l
    obtain ⟨y,hy,c,in'⟩ := (hG.2 j).2 x hx a ha sub l
    exact ⟨y,hy,c,(ex y hy.1 j).mpr in'⟩

end IU311Internal

#print axioms IU311Internal.encode_internal_open_tests
