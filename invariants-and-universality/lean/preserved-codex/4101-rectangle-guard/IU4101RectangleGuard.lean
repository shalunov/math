import IU4101RectangleRows
import IU4101AlignedCore

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101FiniteBasis
open IU4101SignedBasis IU4101BottomBoard IU4101LookupPoolAlignment IU4101AlignedCore IU4101TwoSortStage IU4101RectangleRows IU4102.Native Classical
noncomputable section
namespace IU4101RectangleGuard
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 11000000
set_option maxRecDepth 9200
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def edgeField (P : RawPlan M) (s Z : M.obj) (n m a : N M) :=
  if lo a < n ∧ hi a < m then
    S (cp (coordOf P s (lo a) (hi a) 0) (if requestBit Z (lo a) (hi a) = 1 then 0 else 1))
  else 0

theorem edge_field_code (P : RawPlan M) (s : M.obj) {Z : Γ → M.obj} {n m a : Γ → N M}
    (dZ : V A Z) (dn : Num A n) (dm : Num A m) (da : Num A a) :
    Num A (fun x => edgeField P s (Z x) (n x) (m x) (a x)) :=
  Num.cond ((da.lo.lt dn).and (da.hi.lt dm))
    (((coord_of_code P s da.lo da.hi (Num.const 0)).cp
      (Num.cond ((request_bit_code dZ da.lo da.hi).eq (Num.const 1)) (Num.const 0) (Num.const 1))).s)
    (Num.const 0)

def edgeWord (P : RawPlan M) (s Z : M.obj) (n m : N M) :=
  tab (S (cp n m)) (edgeField P s Z n m)

theorem edge_word_code (P : RawPlan M) (s : M.obj) {Z : Γ → M.obj} {n m : Γ → N M}
    (dZ : V A Z) (dn : Num A n) (dm : Num A m) :
    Num A (fun x => edgeWord P s (Z x) (n x) (m x)) :=
  (dn.cp dm).s.tab (show FnV A (fun x j => edgeField P s (Z x) (n x) (m x) j) from
    edge_field_code P s dZ.up dn.up dm.up (Num.norm (V.last A)))

private theorem pair_in_range {i j n m : N M} (iN : i < n) (jM : j < m) :
    cp i j < S (cp n m) := by
  apply IU823FO.trans _ (next _)
  apply cp_lt
  exact tll (strictR _ jM) (monoL _ (le_of_lt iN))

private theorem request_eq (A B : M.obj) (i j : N M)
    (h : requestBit A i j = 1 ↔ requestBit B i j = 1) :
    requestBit A i j = requestBit B i j := by
  unfold requestBit at *
  by_cases a : M.mem j.v (read M A i.v) <;> by_cases b : M.mem j.v (read M B i.v)
  · simp [a,b]
  · simp [a,b,(nz (M:=M)).symm] at h
  · simp [a,b,(nz (M:=M)).symm] at h
  · simp [a,b]

private theorem field_exact (P : RawPlan M) {C B z s q Z : M.obj}
    (basis : Refined P C B) (sa : M.mem s P.a) (one : IU4102.succ z s) (qX : M.mem q P.X)
    {n m a : N M} (win : lo a < n ∧ hi a < m) :
    Test C q (edgeField P s Z n m a) ↔
      requestBit (read M q s) (lo a) (hi a) = requestBit Z (lo a) (hi a) := by
  have rw' : IU4102.row P.O (coordOf P s (lo a) (hi a) 0).v q ↔
      requestBit (read M q s) (lo a) (hi a) = 1 := by
    rw [oldRow_test P (coord_of_read P sa (lo a) (hi a) 0),and_iff_right qX]
    exact rankone_test P sa one qX _ _ _
  rw [edgeField,ite_eq_left win,Test]
  simp only [pred_s,basis.signed_rows,qX,true_and]
  unfold signed
  rw [lo_cp,hi_cp]
  by_cases bit : requestBit Z (lo a) (hi a) = 1
  · rw [ite_eq_left bit,ite_eq_left rfl,rw']
    simp [bit,sn]
  · rw [ite_eq_right bit,ite_eq_right nz,rw']
    refine ⟨fun h => request_eq _ _ _ _ ⟨fun b => (h (sn _) b).elim,fun b => (bit b).elim⟩,
      fun h _ k => bit (h.symm.trans k)⟩

/-- A genuine finite row in the exact original signed raw basis enforces
    the entire already matched edge rectangle, including all negative tests
    and internally nonstandard finite frontiers. -/
theorem edge_word_exact (P : RawPlan M) {C B z s q Z : M.obj}
    (basis : Refined P C B) (sa : M.mem s P.a) (one : IU4102.succ z s) (qX : M.mem q P.X)
    (n m : N M) :
    IU4102.row B (edgeWord P s Z n m).v q ↔
      ∀ i j : N M, i < n → j < m → requestBit (read M q s) i j = requestBit Z i j := by
  have inside : Inside (edgeField P s Z n m) :=
    graph_exists (edge_field_code P s (V.const Z) (Num.const n) (Num.const m) (Num.norm (V.root M)))
  have len : lo (edgeWord P s Z n m) = S (cp n m) := lo_tab _ _
  have rd (a : N M) (ah : a < S (cp n m)) :
      look (edgeWord P s Z n m) a = edgeField P s Z n m a := look_tab inside ah
  rw [basis.rows,and_iff_right qX,AllTests,len]
  constructor
  · intro r i j ib jb
    have b := pair_in_range ib jb
    have t := r (cp i j) b
    rw [rd _ b] at t
    have e : lo (cp i j) < n ∧ hi (cp i j) < m := by simpa only [lo_cp,hi_cp] using ⟨ib,jb⟩
    simpa only [lo_cp,hi_cp] using (field_exact P basis sa one qX e).mp t
  · intro r a ah
    rw [rd a ah]
    by_cases e : lo a < n ∧ hi a < m
    · exact (field_exact P basis sa one qX e).mpr (r _ _ e.1 e.2)
    · simp [edgeField,e,Test]

/-- The guard does not replace the user's previous signed row. It appends
    all old matched edge constraints as another actual represented row. -/
theorem append_edge_guard (P : RawPlan M) {C B z s q Z : M.obj}
    (basis : Refined P C B) (sa : M.mem s P.a) (one : IU4102.succ z s) (qX : M.mem q P.X)
    (w n m : N M) :
    IU4102.row B (joinWord w (edgeWord P s Z n m)).v q ↔ IU4102.row B w.v q ∧
      ∀ i j : N M, i < n → j < m → requestBit (read M q s) i j = requestBit Z i j := by
  rw [basis.join,edge_word_exact P basis sa one qX]

/-- Filling the reserved chart coordinate is independent of all positive
    coordinates. No existing finite lower pin moves. -/
theorem restore_chart_coordinate {G b : M.obj}
    (dense : DenseChart G) (real : M.sub G (IU311Internal.Cantor M))
    (b0 : IU311Internal.ArrayOn M M.omega b) (n : N M) :
    ∃ b', goodBoard G b' ∧
      IU311Internal.cylinder M M.omega n b b' ∧
      ∀ i, M.mem i M.omega → i ≠ (0 : N M).v → read M b' i = read M b i := by
  let p : Real M := ⟨read M b (0 : N M).v,(M.power_spec _ _).mp (b0.2 _ (0 : N M).ok)⟩
  obtain ⟨q,hq,qG⟩ := dense (IU4101Dictionary.node p n)
  let f := fun i : M.obj => if i = (0 : N M).v then q.v else read M b i
  have fo : V (base M) f :=
    V.ite ((V.root M).eq (V.const (0 : N M).v)) (V.const q.v) ((V.const b).rd (V.root M))
  let b' := IU311Internal.tab M M.omega f
  have bt := IU311Internal.tab_spec M.omega fo
  have arrays : IU311Internal.ArrayOn M M.omega b' := by
    refine ⟨bt.1,fun i iw => ?_⟩
    rw [bt.2 i iw]
    change M.mem (if i = (0 : N M).v then q.v else read M b i) (IU311Internal.Cantor M)
    split
    · exact real _ qG
    · exact b0.2 _ iw
  have zr : read M b' (0 : N M).v = q.v := (bt.2 _ (0 : N M).ok).trans (ite_eq_left rfl)
  have nz' (i : M.obj) (iw : M.mem i M.omega) (ii : i ≠ (0 : N M).v) :
      read M b' i = read M b i := (bt.2 i iw).trans (ite_eq_right ii)
  refine ⟨b',⟨arrays,zr.symm ▸ qG⟩,?_,nz'⟩
  intro i iw j jh
  by_cases e : i = (0 : N M).v
  · subst i
    rw [zr]
    change M.mem j.v p.v ↔ M.mem j.v q.v
    have near := near_of_same_word (real_fits_node p n) hq
    exact near j (show j < lo (IU4101Dictionary.node p n) by simpa only [IU4101Dictionary.node,lo_tab] using jh)
  · rw [nz' i iw e]

private theorem row_as_membership {d X B x : M.obj} (b : IU4101.Basic d X B)
    {i : M.obj} (id : M.mem i d) :
    M.mem x (read M B i) ↔ IU4102.row B i x := by
  let v := legal_read_old b.1 id
  refine ⟨fun h => ⟨_,v,h⟩,?_⟩
  rintro ⟨u,h,hit⟩
  exact IU4103.unique b.1 h v ▸ hit

/-- Extend the actual previously pinned board into the next real dense
    test while preserving an entire original signed raw neighborhood.
    Fixed domain consists of positive physical slots only; restoring the
    reserved residual coordinate stays in both required finite cylinders. -/
theorem next_pinned_prototype (P : RawPlan M) {C B z G c Q pool a x b : M.obj}
    (basis : Refined P C B) (za : M.mem z P.a) (zv : IU4102.void z)
    (chart : Chart P.X B G c) (dense : DenseChart G)
    (tests : IU311Internal.Tests M M.omega M.empty Q)
    (sections : IU311Internal.RawGoodSections M M.omega Q pool)
    (sa : IU311Internal.Small M a) (ad : M.sub a M.omega)
    (n0 : ¬ M.mem (0 : N M).v a) (xx : IU311Internal.ArrayOn M a x)
    (values : ∀ i, M.mem i a → IU311Internal.InPool M pool (read M x i))
    (inj : IU311Internal.Injects M a x) (bG : goodBoard G b)
    (old : ∀ i, M.mem i a → read M b i = read M x i)
    (w j : N M) (wb : IU4102.row B w.v (physicalBoard P.a z c b)) :
    ∃ b', goodBoard G b' ∧ (∀ i, M.mem i a → read M b' i = read M x i) ∧
      IU4102.row B w.v (physicalBoard P.a z c b') ∧ M.mem b' (read M Q j.v) := by
  let U := read M B w.v
  have cor (p : M.obj) : M.mem p U ↔ IU4102.row B w.v p :=
    row_as_membership basis.basic w.ok
  have basicOpen (p : M.obj) (pU : M.mem p U) :
      ∃ i : N M, IU4102.row B i.v p ∧ ∀ q, IU4102.row B i.v q → M.mem q U :=
    ⟨w,(cor p).mp pU,fun q h => (cor q).mpr h⟩
  obtain ⟨n,preserves⟩ := physical_open P basis za zv chart basicOpen bG ((cor _).mpr wb)
  obtain ⟨p,t,pa,pins,cyl,_,_,sub,m,keep⟩ :=
    extends_and_certifies tests sections sa ad xx values inj bG.1
      (IU311Internal.small_nat n) (IU311Internal.bounded_nat n) n j
      (fun i _ ia k _ => by rw [old i ia])
  obtain ⟨b',gb,cross,reads⟩ := restore_chart_coordinate dense chart.real pa (cp n m)
  have cy₁ : IU311Internal.cylinder M n.v n b b' := fun i ib k kh =>
    (cyl i ib k kh).trans (cross i (IU311Internal.bounded_nat n i ib) k (tll kh (cpL _ _)))
  have cy₂ : IU311Internal.cylinder M t m p b' := fun i ib k kh =>
    cross i (sub i ib) k (tll kh (cpR _ _))
  exact ⟨b',gb,fun i ia => (reads i (ad i ia) (fun e => n0 (e ▸ ia))).trans (pins i ia),
    (cor _).mp (preserves _ gb cy₁),keep _ gb.1 cy₂⟩

structure RowBank (P : RawPlan M) (B z G c D U Q : M.obj) : Prop where
  tests : IU311Internal.Tests M M.omega M.empty Q
  open_row : ∀ j : N M, ∀ x, M.mem x (read M U j.v) →
    ∃ w : N M, IU4102.row B w.v x ∧ ∀ y, IU4102.row B w.v y → M.mem y (read M U j.v)
  exact_test : ∀ j : N M, ∀ b, goodBoard G b →
    (M.mem b (read M Q j.v) ↔ M.mem (physicalBoard P.a z c b) (read M U j.v))
  exact_core : ∀ x, M.mem x P.X →
    (M.mem x D ↔ ∀ j : N M, M.mem x (read M U j.v))

private theorem bank_row {d U x j : M.obj} {T : M.obj → Prop}
    (g : IU4102.graph U (IU4102.el d) T) (h : M.mem j d) :
    M.mem x (read M U j) ↔ IU4102.row U j x := by
  let v := legal_read_old g h
  refine ⟨fun l => ⟨_,v,l⟩,?_⟩
  rintro ⟨y,e,m⟩
  exact IU4103.unique g e v ▸ m

/-- Per-test physical agreement is retained, not collapsed to the
    single conjunction `Pass`. This is needed to read the next real
    open test as an actual signed neighborhood before realizing it. -/
theorem actual_row_bank (P : RawPlan M) {C B z G c D : M.obj}
    (basis : Refined P C B) (za : M.mem z P.a) (zv : IU4102.void z)
    (chart : Chart P.X B G c) (dense : DenseChart G) (core : IU4101.Core M.omega P.X B D) :
    ∃ U Q, RowBank P B z G c D U Q := by
  obtain ⟨_,U,g,opens,all⟩ := core
  obtain ⟨Q,gQ,eQ⟩ := IU311Internal.map_exists M.omega
    (board_open_set_code (V.const P.a) (V.const z) (V.const G) (V.const c)
      ((V.const U).rd (V.root M)))
  have rd (i : N M) : read M Q i.v = boardOpenSet P.a z G c (read M U i.v) := eQ i.v i.ok
  have op (i : N M) (x : M.obj) (h : M.mem x (read M U i.v)) :
      ∃ w : N M, IU4102.row B w.v x ∧ ∀ y, IU4102.row B w.v y → M.mem y (read M U i.v) := by
    obtain ⟨w,ww,wx,k⟩ := (opens i.v i.ok).1 x ((bank_row g i.ok).mp h)
    exact ⟨⟨w,ww⟩,wx,fun y wy => (bank_row g i.ok).mpr (k y wy)⟩
  have de (i w : N M) (exist : ∃ x, IU4102.row B w.v x) :
      ∃ x, IU4102.row B w.v x ∧ M.mem x (read M U i.v) := by
    obtain ⟨x,wx,ux⟩ := (opens i.v i.ok).2 w.v w.ok exist
    exact ⟨x,wx,(bank_row g i.ok).mpr ux⟩
  refine ⟨U,Q,⟨⟨gQ,fun j => ?_⟩,op,fun j b hb => ?_,fun x hx => ?_⟩⟩
  · rw [rd]
    exact ⟨opened_board _ _ _ _ _,dense_board P basis za zv chart dense (op j) (de j)⟩
  · rw [rd]
    exact board_open_represents P basis za zv chart (op j) hb
  · change x ∈ D ↔ ∀ j : N M, M.mem x (read M U j.v)
    rw [all,and_iff_right (show x ∈ P.X from hx)]
    exact ⟨fun f j => (bank_row g j.ok).mpr (f j.v j.ok),
      fun f j jw => (bank_row g jw).mp (f ⟨j,jw⟩)⟩

theorem actual_aligned_row_bank (P : RawPlan M) {C B z G c D : M.obj}
    (basis : Refined P C B) (za : M.mem z P.a) (zv : IU4102.void z)
    (chart : Chart P.X B G c) (dense : DenseChart G) (core : IU4101.Core M.omega P.X B D) :
    ∃ U Q p K, RowBank P B z G c D U Q ∧ IU311Internal.Raw M (Aligned p) K ∧
      (∀ m : N M, PoolLocated (Aligned p) (lo m) m) ∧
      IU311Internal.RawGoodSections M M.omega Q (Aligned p) := by
  obtain ⟨U,Q,bank⟩ := actual_row_bank P basis za zv chart dense core
  obtain ⟨ι,_,hi⟩ := IU311Internal.map_exists M.omega (V.root M)
  have i (a : M.obj) (h : M.mem a M.omega) : read M ι a = a := hi a h
  obtain ⟨p,K,_,g,sections⟩ := IU311Internal.actual_raw_good_sections
    (fun j k jh kh eq => (i j jh).symm.trans (eq.trans (i k kh)))
    (fun j h => (i j h).symm ▸ h) bank.tests
  obtain ⟨raw,located⟩ := aligned_raw g.raw
  exact ⟨U,Q,p,K,bank,raw,located,aligned_good_sections sections⟩

/-- The pinned dense step chooses a genuine next prototype and an actual
    signed neighborhood certifying the *physical* Core hit. No agreement
    beyond the preserved guard or claimed original test is assumed. -/
theorem next_pinned_signed_guard (P : RawPlan M) {C B z G c D U Q pool a x b : M.obj}
    (basis : Refined P C B) (za : M.mem z P.a) (zv : IU4102.void z)
    (chart : Chart P.X B G c) (dense : DenseChart G)
    (bank : RowBank P B z G c D U Q)
    (sections : IU311Internal.RawGoodSections M M.omega Q pool)
    (sa : IU311Internal.Small M a) (ad : M.sub a M.omega)
    (n0 : ¬ M.mem (0 : N M).v a) (xx : IU311Internal.ArrayOn M a x)
    (values : ∀ i, M.mem i a → IU311Internal.InPool M pool (read M x i))
    (inj : IU311Internal.Injects M a x) (bG : goodBoard G b)
    (old : ∀ i, M.mem i a → read M b i = read M x i)
    (w j : N M) (wb : IU4102.row B w.v (physicalBoard P.a z c b)) :
    ∃ b', goodBoard G b' ∧ (∀ i, M.mem i a → read M b' i = read M x i) ∧
      ∃ h : N M, IU4102.row B h.v (physicalBoard P.a z c b') ∧
        ∀ q, IU4102.row B h.v q → IU4102.row B w.v q ∧ M.mem q (read M U j.v) := by
  obtain ⟨b',bg,pins,wr,hit⟩ :=
    next_pinned_prototype P basis za zv chart dense bank.tests sections sa ad n0 xx values inj bG old w j wb
  obtain ⟨u,ur,cert⟩ := bank.open_row j _ ((bank.exact_test j b' bg).mp hit)
  exact ⟨b',bg,pins,joinWord w u,(basis.join w u _).mpr ⟨wr,ur⟩,
    fun q h => let k := (basis.join w u q).mp h; ⟨k.1,cert q k.2⟩⟩

end IU4101RectangleGuard
