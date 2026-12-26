import IU311ActualGenericRaw

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000

def localWordReal (v i : N M) : Real M := tape (fun k => look (look v i) k)

theorem localWordReal_rv {Γ : Type u} {A : Ctx M Γ} {v i : Γ → N M}
    (hv : Num A v) (hi : Num A i) : RV A (fun s => localWordReal (v s) (i s)) := by
  apply FnV.tape
  exact (hv.up.look hi.up).look (Num.norm (V.last A))

theorem localWordReal_hits (v i : N M) : IU821FO.InCyl (localWordReal v i) (look v i) := by
  have ins : Inside (fun k => look (look v i) k) := graph_exists
    ((Num.const _).look (Num.norm (V.root M)))
  exact fun k _ => ins.bit_tape k

def boxSeed (M : Model.{u}) (m v : N M) :=
  tab M (S m).v (fun i => (localWordReal v (asN M i)).v)

theorem boxSeed_array (m v : N M) : ArrayOn M (S m).v (boxSeed M m v) := by
  have h := tab_spec (S m).v (localWordReal_rv (Num.const v) (Num.norm (V.root M))).v
  refine ⟨h.1,fun i hi => ?_⟩
  rw [boxSeed,h.2 i hi]
  exact (real_iff M _).mpr ⟨_,rfl⟩

theorem boxSeed_read (m v i : N M) (h : i < S m) :
    read M (boxSeed M m v) i.v = (localWordReal v i).v := by
  have e := (tab_spec (S m).v (localWordReal_rv (Num.const v) (Num.norm (V.root M))).v).2 i.v h
  rwa [asN_v] at e

def BoxOn (M : Model.{u}) (m v : N M) (x : M.obj) :=
  ∀ i, i < S m → IU821FO.InCyl (view M (read M x i.v)) (look v i)

theorem dBoxOn {Γ : Type u} {A : Ctx M Γ} {m v : Γ → N M} {x : Γ → M.obj}
    (hm : Num A m) (hv : Num A v) (hx : V A x) : D A (fun s => BoxOn M (m s) (v s) (x s)) := by
  unfold BoxOn
  apply D.allN
  let k := Num.norm (V.last A)
  exact (k.lt hm.up.s).imp (IU821FO.inCylD (RV.view (hx.up.rd k.v)) (hv.up.look k))

theorem dense_hits_box {U : M.obj} (m v : N M) (hd : DenseRel M (S m).v M.empty U) :
    ∃ x, ArrayOn M (S m).v x ∧ BoxOn M m v x ∧ M.mem x U := by
  obtain ⟨n,bound⟩ := IU622F.uniform (P:=fun i k => lo (look v i) ≤ k)
    (((Num.const v).look (Num.norm (V.last (base M)).up)).lo.le (Num.norm (V.last (base M).up)))
    (fun _ _ _ h f => ll f h) (S m) (fun i _ => ⟨_,refl _⟩)
  obtain ⟨x,hx,c,e⟩ := hd (boxSeed M m v) ⟨boxSeed_array _ _,empty_sub _⟩
    (S m).v (small_nat _) (fun _ h => h) n
  refine ⟨x,hx.1,fun i hi => ?_,e⟩
  have eq (j : N M) (hj : j < lo (look v i)) :
      bit (localWordReal v i) j = bit (view M (read M x i.v)) j := by
    have e := c i.v hi j (tll hj (bound i hi))
    rw [boxSeed_read _ _ _ hi] at e
    obtain ⟨y,hy⟩ := (real_iff _ _).mp (hx.1.2 i.v hi)
    rw [hy] at e
    rw [hy,view_eq]
    unfold bit
    simp only [e]
  exact (localWordReal_hits v i).transfer eq

def refBoxDigit (x : M.obj) (v n i : N M) :=
  put (look v i) (IU821FO.Cyl (view M (read M x i.v)) (S (plus (lo (look v i)) n)))

theorem refBoxDigit_num (x : M.obj) (v n : N M) :
    Num (base M) (fun t => refBoxDigit x v n (asN M t)) := by
  let i := Num.norm (V.root M)
  let w := (Num.const v).look i
  unfold refBoxDigit IU821FO.Cyl
  apply w.put
  apply Num.tab ((w.lo.add (Num.const n)).s)
  exact (RV.view ((V.const x).rd i.v)).up.bit.call (Num.norm (V.last (base M)))

def refBox (x : M.obj) (m v n : N M) := IU823FO.tab (S m) (refBoxDigit x v n)

theorem refBox_at (x : M.obj) {m v n i : N M} (hi : i < S m) :
    look (refBox x m v n) i = refBoxDigit x v n i :=
  look_tab (graph_exists (refBoxDigit_num x v n)) hi

theorem certify_open_dense_box {U : M.obj} (m v : N M)
    (ho : OpenRel M (S m).v M.empty U) (hd : DenseRel M (S m).v M.empty U) :
    ∃ w, (∀ i, i < S m → Pre (look v i) (look w i)) ∧
      ∀ x, ArrayOn M (S m).v x → BoxOn M m w x → M.mem x U := by
  obtain ⟨x,hx,bx,mem⟩ := dense_hits_box m v hd
  obtain ⟨s,_,sd,n,inside⟩ := ho x ⟨hx,empty_sub _⟩ mem
  refine ⟨refBox x m v n,fun i h => ?_, fun y hy by' => inside _ ⟨hy,empty_sub _⟩ ?_⟩
  · rw [refBox_at x h]
    exact prePut _ _
  · intro r rs k hk
    let i : N M := ⟨r,bounded_nat (S m) _ (sd _ rs)⟩
    have im : i < S m := sd _ rs
    have old := bx i im
    have lt : lo (look v i) < S (plus (lo (look v i)) n) := llt (leP _ _) (next _)
    obtain ⟨same,len⟩ := IU821FO.through old lt
    have other := by' i im
    rw [refBox_at x im] at other
    have ee := same.same other
    have inside : k < lo (refBoxDigit x v n i) := by
      unfold refBoxDigit
      rw [len]
      exact tll hk (ll (leQ _ _) (.inr (next _)))
    have e := ee k inside
    exact (view_mem (hx.2 _ im) k).symm.trans
      (Iff.trans (by change bit (view M (read M x i.v)) k = 1 ↔ bit (view M (read M y i.v)) k = 1; rw [e])
        (view_mem (hy.2 _ im) k))

def wordCert (M : Model.{u}) (U : M.obj) (m w : N M) :=
  ∀ x, ArrayOn M (S m).v x → BoxOn M m w x → M.mem x U

theorem dWordCert {Γ : Type u} {A : Ctx M Γ} {U : Γ → M.obj} {m w : Γ → N M}
    (hU : V A U) (hm : Num A m) (hw : Num A w) : D A (fun s => wordCert M (U s) (m s) (w s)) := by
  unfold wordCert
  apply D.all
  apply D.imp (dArray hm.up.s.v (V.last _))
  apply D.imp (dBoxOn hm.up hw.up (V.last _))
  exact (V.last _).mem hU.up

def boardTable (M : Model.{u}) (T : M.obj) :=
  cut M (PairBound M M.omega M.omega) fun code =>
    ∃ m j w : N M, code = M.ordered (cp m j).v w.v ∧ wordCert M (read M T (cp m j).v) m w

theorem boardTable_exact (T : M.obj) (m j w : N M) :
    IU622F.Cell (boardTable M T) m j w ↔ wordCert M (read M T (cp m j).v) m w := by
  change M.mem (M.ordered (cp m j).v w.v) (boardTable M T) ↔ _
  unfold boardTable
  have d : D (base M) (fun code => ∃ m j w : N M,
      code = M.ordered (cp m j).v w.v ∧ wordCert M (read M T (cp m j).v) m w) := by
    apply D.exN
    apply D.exN
    apply D.exN
    apply D.and
    · obj311
    · apply dWordCert <;> repeat' first | apply Num.cp | fo4
  rw [mem_cut _ d]
  constructor
  · rintro ⟨_,a,b,c,h,hc⟩
    obtain ⟨r,s⟩ := op_inj h
    have ec : w = c := N.ext s
    have ab : cp m j = cp a b := N.ext r
    have a' : m = a := by simpa only [lo_cp] using congrArg lo ab
    have b' : j = b := by simpa only [hi_cp] using congrArg hi ab
    subst a
    subst b
    subst c
    exact hc
  · exact fun h => ⟨pair_mem (cp m j).ok w.ok,m,j,w,rfl,h⟩

/-- An actual internally coded table of finite-board dense open tests
becomes a generic word-box bank on the unchanged arities. -/
theorem boardTable_dense (T : M.obj) (h : ∀ m j : N M,
    OpenRel M (S m).v M.empty (read M T (cp m j).v) ∧
    DenseRel M (S m).v M.empty (read M T (cp m j).v)) : IU622F.Dense (boardTable M T) := by
  intro m j v
  obtain ⟨w,g,s⟩ := certify_open_dense_box m v (h m j).1 (h m j).2
  exact ⟨w,(boardTable_exact T m j w).mpr s,g⟩

def PhysicalBoard (M : Model.{u}) (f : M.obj) (m : N M) (tags : Fn M) (vals : N M → Real M) :=
  tab M (S m).v (fun r => (physicalPool M f (tags (asN M r)) (vals (asN M r))).v)

theorem physicalBoard_read (f : M.obj) (m : N M) (tags : Fn M) (vals : N M → Real M)
    (hv : Num (base M) (fun r => tags (asN M r))) (hr : RV (base M) (fun r => vals (asN M r)))
    (i : N M) (hi : i < S m) :
    read M (PhysicalBoard M f m tags vals) i.v = (physicalPool M f (tags i) (vals i)).v := by
  have e := (tab_spec _ (vPhysicalPool f hv hr).v).2 i.v hi
  rwa [asN_v] at e

theorem finite_board_raw_tests (T : M.obj) (h : ∀ m j : N M,
    OpenRel M (S m).v M.empty (read M T (cp m j).v) ∧
    DenseRel M (S m).v M.empty (read M T (cp m j).v)) :
    ∃ P K f, GenericRawPool M (boardTable M T) P K f ∧
      ∀ (m j : N M) (tags : Fn M) (vals : N M → Real M),
        Num (base M) (fun r => tags (asN M r)) → RV (base M) (fun r => vals (asN M r)) →
        (∀ i k, i < S m → k < S m →
          physicalPool M f (tags i) (vals i) = physicalPool M f (tags k) (vals k) → i = k) →
        ArrayOn M (S m).v (PhysicalBoard M f m tags vals) ∧
          M.mem (PhysicalBoard M f m tags vals) (read M T (cp m j).v) := by
  obtain ⟨P,K,f,raw⟩ := actual_generic_raw_pool (boardTable_dense T h)
  refine ⟨P,K,f,raw,fun m j tags vals hv hr inj => ?_⟩
  obtain ⟨box,c,fill⟩ := raw.tests m j tags vals hv hr inj
  have ar : ArrayOn M (S m).v (PhysicalBoard M f m tags vals) := by
    refine ⟨(tab_spec _ (vPhysicalPool f hv hr).v).1,fun r hi => ?_⟩
    let i : N M := ⟨r,bounded_nat (S m) _ hi⟩
    change M.mem (read M (PhysicalBoard M f m tags vals) i.v) (Cantor M)
    rw [physicalBoard_read f m tags vals hv hr i hi]
    exact (real_iff M _).mpr ⟨_,rfl⟩
  exact ⟨ar,(boardTable_exact T m j box).mp c _ ar (fun i hi => by
    rw [physicalBoard_read f m tags vals hv hr i hi,view_eq]
    exact fill i hi)⟩

end IU311Internal

#print axioms IU311Internal.certify_open_dense_box
#print axioms IU311Internal.boardTable_dense
#print axioms IU311Internal.finite_board_raw_tests
