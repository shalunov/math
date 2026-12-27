import IU4101BottomBoard
import IU311InternalPinnedBank

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101BottomBoard Classical
noncomputable section
namespace IU4101AnchoredBoard
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 10000000
set_option maxRecDepth 8500
local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def atZeroTest (M : Model.{u}) (S : M.obj) :=
  IU311Internal.cut M (IU311Internal.Boards M M.omega)
    (fun b => M.mem (read M b (0 : N M).v) S)

theorem at_zero_code {S : Γ → M.obj} (ds : V A S) :
    V A (fun t => atZeroTest M (S t)) :=
  IU311Internal.vCut (V.const _) (((V.last A).rd (V.const (0 : N M).v)).mem ds.up)

theorem at_zero_iff {S b : M.obj} (hb : IU311Internal.ArrayOn M M.omega b) :
    M.mem b (atZeroTest M S) ↔ M.mem (read M b (0 : N M).v) S := by
  unfold atZeroTest
  rw [IU311Internal.mem_cut _ (((V.root M).rd (V.const (0 : N M).v)).mem (V.const S)),
    and_iff_right ((IU311Internal.mem_boards _ _).mpr hb)]

def changeAtZero (M : Model.{u}) (b x : M.obj) :=
  IU311Internal.tab M M.omega (patchVal (0 : N M).v b x)

theorem change_spec {b x : M.obj} (hb : IU311Internal.ArrayOn M M.omega b)
    (hx : M.mem x (IU311Internal.Cantor M)) :
    IU311Internal.ArrayOn M M.omega (changeAtZero M b x) ∧
      read M (changeAtZero M b x) (0 : N M).v = x ∧
      ∀ i, M.mem i M.omega → i ≠ (0 : N M).v →
        read M (changeAtZero M b x) i = read M b i := by
  unfold changeAtZero
  have a := IU311Internal.tab_spec M.omega
    (patch_code (V.const (0 : N M).v) (V.const b) (V.const x) (V.root M))
  refine ⟨⟨a.1,fun i iw => ?_⟩,?_,fun i iw ne => ?_⟩
  · rw [a.2 _ iw]
    unfold patchVal
    split
    · exact hx
    · exact hb.2 _ iw
  · rw [a.2 _ (0 : N M).ok]
    simp [patchVal]
  · rw [a.2 _ iw]
    simp [patchVal,ne]

private theorem equal_bits {a b : M.obj} (ha : M.mem a (IU311Internal.Cantor M))
    (hb : M.mem b (IU311Internal.Cantor M)) (i : N M)
    (h : M.mem i.v a ↔ M.mem i.v b) :
    bit (view M a) i = bit (view M b) i := by
  obtain ⟨r,hr⟩ := (IU311Internal.real_iff _ _).mp ha
  obtain ⟨s,hs⟩ := (IU311Internal.real_iff _ _).mp hb
  rw [hr,hs,view_eq,view_eq]
  unfold bit
  rw [hr,hs] at h
  simp only [h]

private theorem prefix_word (x : Real M) (n : N M) : Fits x (tab n (bit x)) := by
  intro i hi
  change i < lo (tab n (bit x)) at hi
  rw [lo_tab] at hi
  rw [look_tab (bitIn _) hi,bit_bool]

theorem pullback_zero_open_dense {S : M.obj} (hS : IU4101Cantor.DenseOpen M S) :
    IU311Internal.OpenRel M M.omega M.empty (atZeroTest M S) ∧
      IU311Internal.DenseRel M M.omega M.empty (atZeroTest M S) := by
  constructor
  · intro b hb pass
    obtain ⟨x,hx⟩ := (IU311Internal.real_iff _ _).mp (hb.1.2 _ (0 : N M).ok)
    have e := (at_zero_iff hb.1).mp pass
    rw [hx] at e
    obtain ⟨k,hk,force⟩ := hS.2.1 x e
    let d := M.singleton (0 : N M).v
    have sub : M.sub d M.omega := fun i hi =>
      ((IU311Internal.singleton_iff_value _ _ _).mp hi).symm ▸ (0 : N M).ok
    refine ⟨d,IU311Internal.small_one _,sub,lo k,fun y hy near => ?_⟩
    have z : M.mem (0 : N M).v d := (IU311Internal.singleton_iff_value _ _ _).mpr rfl
    obtain ⟨r,hr⟩ := (IU311Internal.real_iff _ _).mp (hy.1.2 _ (0 : N M).ok)
    apply (at_zero_iff hy.1).mpr
    rw [hr]
    apply force
    intro j jn
    have a := near _ z j jn
    have q := equal_bits (hb.1.2 _ (0 : N M).ok) (hy.1.2 _ (0 : N M).ok) j a
    rw [hx,hr,view_eq,view_eq] at q
    exact q.symm.trans (hk _ jn)
  · intro b hb d _ sub n
    obtain ⟨x,hx⟩ := (IU311Internal.real_iff _ _).mp (hb.1.2 _ (0 : N M).ok)
    obtain ⟨r,hr,rr⟩ := hS.2.2 (tab n (bit x))
    have rc : M.mem r.v (IU311Internal.Cantor M) :=
      (IU311Internal.real_iff _ _).mpr ⟨_,rfl⟩
    obtain ⟨y,y0,ys⟩ := change_spec hb.1 rc
    refine ⟨changeAtZero M b r.v,⟨y,IU311Internal.empty_sub _⟩,?_,
      (at_zero_iff y).mpr (y0.symm ▸ rr)⟩
    intro i ih k kn
    by_cases e : i = (0 : N M).v
    · subst i
      rw [y0,hx]
      have hkn : k < lo (tab n (bit x)) := by rwa [lo_tab]
      have e := ((prefix_word x n) _ hkn).trans (hr _ hkn).symm
      exact IU821FO.bit_one.symm.trans ((Iff.of_eq (congrArg (· = (1 : N M)) e)).trans IU821FO.bit_one)
    · rw [ys _ (sub _ ih) e]

def mergedRow (M : Model.{u}) (Q U : M.obj) (i : N M) :=
  if lo i = 0 then read M Q (hi i).v else atZeroTest M (read M U (hi i).v)

theorem merged_row_code {Q U : Γ → M.obj} {i : Γ → N M}
    (dQ : V A Q) (dU : V A U) (di : Num A i) :
    V A (fun t => mergedRow M (Q t) (U t) (i t)) :=
  V.ite (di.lo.eq (Num.const 0)) (dQ.rd di.hi.v) (at_zero_code (dU.rd di.hi.v))

theorem joined_tests {Q G : M.obj} (original : IU311Internal.Tests M M.omega M.empty Q)
    (gcore : IU4101Cantor.CodedCore M G) :
    ∃ W U, IU311Internal.Tests M M.omega M.empty W ∧
      (∀ b, IU311Internal.ArrayOn M M.omega b → (IU311Internal.Pass M W b ↔
        IU311Internal.Pass M Q b ∧ goodBoard G b)) ∧
      (∀ r, M.mem r G ↔ M.mem r (IU311Internal.Cantor M) ∧ ∀ i : N M, M.mem r (read M U i.v)) ∧
      (∀ i : N M, ∃ j : N M, ∀ b, IU311Internal.ArrayOn M M.omega b →
        (M.mem b (read M W j.v) ↔ M.mem (read M b (0 : N M).v) (read M U i.v))) := by
  obtain ⟨_,U,_,dense,g⟩ := gcore
  obtain ⟨W,gW,rdW⟩ := IU311Internal.map_exists M.omega
    (merged_row_code (V.const Q) (V.const U) (Num.norm (V.root M)))
  have rd (i : N M) : read M W i.v = mergedRow M Q U i := by
    have h := rdW _ i.ok
    rwa [asN_v] at h
  refine ⟨W,U,⟨gW,fun i => ?_⟩,?_,g,fun i => ?_⟩
  · rw [rd]
    unfold mergedRow
    split
    · exact original.2 _
    · exact pullback_zero_open_dense (dense _)
  · intro b ab
    constructor
    · intro pass
      refine ⟨fun i => ?_,ab,(g _).mpr ⟨ab.2 _ (0 : N M).ok,fun i => ?_⟩⟩
      · have h := pass (cp 0 i)
        rwa [rd,mergedRow,lo_cp,hi_cp,ite_eq_left rfl] at h
      · have h := pass (cp 1 i)
        rwa [rd,mergedRow,lo_cp,hi_cp,ite_eq_right nz,at_zero_iff ab] at h
    · rintro ⟨pass,_,valid⟩ i
      rw [rd]
      unfold mergedRow
      split
      · exact pass _
      · exact (at_zero_iff ab).mpr ((g _).mp valid |>.2 _)
  · refine ⟨cp 1 i,fun b hb => ?_⟩
    rw [rd,mergedRow,lo_cp,hi_cp,ite_eq_right nz,at_zero_iff hb]

def tailDomain (M : Model.{u}) := IU311Internal.finiteComplement M M.omega (M.singleton M.empty)

theorem tail_not_zero (M : Model.{u}) : ¬ M.mem M.empty (tailDomain M) := by
  intro h
  exact ((IU311Internal.mem_finiteComplement _ _).mp h).2
    ((IU311Internal.singleton_iff_value _ _ _).mpr rfl)

theorem wide_eq (M : Model.{u}) : IU311Internal.widerDomain M (tailDomain M) = M.omega := by
  apply M.ext
  intro i
  change M.mem i (IU311Internal.plusSet M (M.singleton M.empty) (tailDomain M)) ↔ M.mem i M.omega
  rw [IU311Internal.plus_mem]
  unfold tailDomain
  rw [IU311Internal.mem_finiteComplement]
  have h : M.mem i (M.singleton M.empty) → M.mem i M.omega := fun hi =>
    ((IU311Internal.singleton_iff_value _ _ _).mp hi).symm ▸ (0 : N M).ok
  constructor
  · exact fun p => p.elim h And.left
  · intro iw
    by_cases j : M.mem i (M.singleton M.empty)
    · exact .inl j
    · exact .inr ⟨iw,j⟩

def anchor (P : M.obj) (r : Real M) := view M (read M (IU311Internal.firstPool M P) r.v)

def pinnedTests (P W : M.obj) (r : Real M) := IU311Internal.pinnedBank M
    (tailDomain M) (M.singleton M.empty) (IU311Internal.oneBoard M M.empty (anchor P r)) W

def attachZero (P : M.obj) (r : Real M) (y : M.obj) := IU311Internal.glue M
    M.omega (M.singleton M.empty) (IU311Internal.oneBoard M M.empty (anchor P r)) y

theorem attach_spec {P y : M.obj} (r : Real M) (hy : IU311Internal.ArrayOn M (tailDomain M) y) :
    IU311Internal.ArrayOn M M.omega (attachZero P r y) ∧
      read M (attachZero P r y) (0 : N M).v = (anchor P r).v ∧
      ∀ i, M.mem i (tailDomain M) → read M (attachZero P r y) i = read M y i := by
  let ap := IU311Internal.oneBoard M M.empty (anchor P r)
  have fits := (IU311Internal.oneBoard_valid M.empty (anchor P r)).1
  have sp := IU311Internal.complement_splits (d:=M.omega) (a:=M.singleton M.empty)
    (fun i hi => ((IU311Internal.singleton_iff_value _ _ _).mp hi).symm ▸ (0 : N M).ok)
  have zero : M.mem (0 : N M).v (M.singleton M.empty) :=
    (IU311Internal.singleton_iff_value _ _ _).mpr rfl
  refine ⟨(sp.fits fits hy).1,?_,fun i iw => IU311Internal.read_glue_right sp ap y i iw⟩
  change read M (IU311Internal.glue M M.omega (M.singleton M.empty) ap y) (0 : N M).v = (anchor P r).v
  rw [IU311Internal.read_glue_left sp ap y _ zero]
  exact IU311Internal.singleton_read M.empty (anchor P r)

theorem pinned_pass {P W y : M.obj} (r : Real M) (hy : IU311Internal.ArrayOn M (tailDomain M) y) :
    IU311Internal.Pass M (pinnedTests P W r) y ↔ IU311Internal.Pass M W (attachZero P r y) := by
  constructor <;> intro h i
  · have e := h i
    unfold pinnedTests at e
    rw [IU311Internal.pinnedBank_read,show IU311Internal.plusSet M (M.singleton M.empty) (tailDomain M) = M.omega from wide_eq M] at e
    exact (IU311Internal.tail_iff hy _ _ _ _).mp e
  · unfold pinnedTests
    rw [IU311Internal.pinnedBank_read,show IU311Internal.plusSet M (M.singleton M.empty) (tailDomain M) = M.omega from wide_eq M]
    exact (IU311Internal.tail_iff hy _ _ _ _).mpr (h i)

private theorem nonempty_tail (M : Model.{u}) :
    ∃ y, IU311Internal.Fits M (tailDomain M) M.empty y := by
  obtain ⟨r⟩ := (show Nonempty (Real M) from ⟨tape (fun _ => (0 : N M))⟩)
  obtain ⟨y,hy,rd⟩ := IU311Internal.map_exists (tailDomain M) (V.const r.v)
  exact ⟨y,⟨hy,fun i hi => (rd _ hi).symm ▸ (IU311Internal.real_iff _ _).mpr ⟨r,rfl⟩⟩,
    IU311Internal.empty_sub _⟩

theorem anchor_on_chart {W U G P K : M.obj} (r : Real M) (raw : IU311Internal.Raw M P K)
    (good : IU311Internal.RawGoodSections M M.omega W P)
    (characterize : ∀ x, M.mem x G ↔ M.mem x (IU311Internal.Cantor M) ∧
      ∀ i : N M, M.mem x (read M U i.v))
    (windows : ∀ i : N M, ∃ j : N M, ∀ b, IU311Internal.ArrayOn M M.omega b →
      (M.mem b (read M W j.v) ↔ M.mem (read M b (0 : N M).v) (read M U i.v))) :
    M.mem (anchor P r).v G ∧
      IU311Internal.Tests M (tailDomain M) M.empty (pinnedTests P W r) ∧
      IU311Internal.RawGoodSections M (tailDomain M) (pinnedTests P W r) (IU311Internal.laterPools M P) := by
  have use := IU311Internal.pinned_bank_same_raw (tail_not_zero M) raw ((wide_eq M).symm ▸ good) r
  change IU311Internal.Tests M (tailDomain M) M.empty (pinnedTests P W r) ∧
    IU311Internal.RawGoodSections M (tailDomain M) (pinnedTests P W r) (IU311Internal.laterPools M P) at use
  refine ⟨(characterize _).mpr ⟨(IU311Internal.real_iff _ _).mpr ⟨_,rfl⟩,fun i => ?_⟩,use⟩
  obtain ⟨j,window⟩ := windows i
  obtain ⟨x,hx⟩ := nonempty_tail M
  obtain ⟨y,hy,_,hit⟩ := (use.1.2 j).2 x hx _ (IU311Internal.small_empty M) (IU311Internal.empty_sub _) 0
  unfold pinnedTests at hit
  rw [IU311Internal.pinnedBank_read,show IU311Internal.plusSet M (M.singleton M.empty) (tailDomain M) = M.omega from wide_eq M] at hit
  have found := (IU311Internal.tail_iff hy.1 _ _ _ _).mp hit
  have att := attach_spec (P:=P) r hy.1
  change M.mem (attachZero P r y) (read M W j.v) at found
  rw [← att.2.1]
  exact (window _ att.1).mp found

open InvariantsUniversality.Chapter6.InternalJ in
theorem full_cantor_core (M : Model.{u}) : IU4101Cantor.CodedCore M (cantor M) := by
  obtain ⟨g,h,r⟩ := graph_exists_on M.omega (B:=fun S => M.sub S (cantor M))
    (V.const (cantor M)) (fun _ _ _ k => k)
  have e (i : N M) : read M g i.v = cantor M := read_spec h (r _ i.ok)
  refine ⟨fun _ y => y,g,h,fun i => ?_,fun r => ⟨fun x => ⟨x,fun i => (e i).symm ▸ x⟩,And.left⟩⟩
  rw [e]
  refine ⟨fun _ h => h,fun x _ => ⟨tab 0 (bit x),prefix_word x 0,fun y _ => (M.power_spec _ _).mpr y.sub⟩,?_⟩
  intro w
  obtain ⟨x,h,ex⟩ := IU4101PhysicalTopology.fullCantor_dense M w
  exact ⟨x,h,ex⟩

open IU4101PhysicalTopology IU4101FiniteBasis in
/-- At every fixed seed in pool zero the residual source chart really
    lies in its internal dense Gδ image.  All finite later-pool marks
    still have dense open sections; the whole passing tail is sent
    into the unaltered original signed physical core. -/
theorem actual_anchored_payloads (P : RawPlan M) {C B z G c D : M.obj}
    (basis : Refined P C B) (za : M.mem z P.a) (zv : IU4102.void z)
    (chart : Chart P.X B G c) (dense : DenseChart G)
    (gcore : IU4101Cantor.CodedCore M G) (core : IU4101.Core M.omega P.X B D) :
    ∃ W pools K, IU311Internal.Raw M pools K ∧
      IU311Internal.Raw M (IU311Internal.laterPools M pools) (IU311Internal.firstPool M pools) ∧
      ∀ r : Real M, M.mem (anchor pools r).v G ∧
        IU311Internal.Tests M (tailDomain M) M.empty (pinnedTests pools W r) ∧
        IU311Internal.RawGoodSections M (tailDomain M) (pinnedTests pools W r)
          (IU311Internal.laterPools M pools) ∧
        ∀ y, IU311Internal.ArrayOn M (tailDomain M) y →
          (IU311Internal.Pass M (pinnedTests pools W r) y ↔
            M.mem (physicalBoard P.a z c (attachZero pools r y)) D) := by
  obtain ⟨Q,tQ,cross⟩ := actual_board_tests P basis za zv chart dense core
  obtain ⟨W,U,tW,join,chars,windows⟩ := joined_tests tQ gcore
  obtain ⟨s,gs,es⟩ := IU311Internal.map_exists M.omega (V.root M)
  have inj : IU311Internal.Injects M M.omega s :=
    fun i j iw jw eq => (es i iw).symm.trans (eq.trans (es j jw))
  have num : ∀ i, M.mem i M.omega → M.mem (read M s i) M.omega :=
    fun i iw => (es i iw).symm ▸ iw
  obtain ⟨p,K,f,raw,sec⟩ := IU311Internal.actual_raw_good_sections inj num tW
  refine ⟨W,p,K,raw.raw,IU311Internal.raw_tail raw.raw,fun r => ?_⟩
  obtain ⟨valid,tests,ready⟩ := anchor_on_chart r raw.raw sec chars windows
  refine ⟨valid,tests,ready,fun y hy => ?_⟩
  have ats := attach_spec (P:=p) r hy
  have gb : goodBoard G (attachZero p r y) := ⟨ats.1,ats.2.1.symm ▸ valid⟩
  rw [pinned_pass r hy,join _ ats.1,and_iff_left gb,cross _ gb]

end IU4101AnchoredBoard
