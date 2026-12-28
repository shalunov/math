import IU4101ChartEndpoint
import IU4102PairConstraints

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101MarkerSpine
open IU4101CanonicalRawPoint IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
open IU4101BottomPhysicalPlacement IU4101CanonicalBottomBank IU4101LookupPoolAlignment
open IU4101PhysicalEdgeRows IU4101LimitLocation IU4101LookupBank IU4101LimitActualPath IU4101ZeroPrefix Classical
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

variable (s : Setting M) (h : Batch M) {D₀ d t i : M.obj} {k l : N M}

/-- The intersection is a set in the same model, on the original ranked alphabet. -/
def shared (b : Book M) (d t i : M.obj) :=
  IU311Internal.cut M (alphabet b d i) (fun x => M.mem x (alphabet b t i))

theorem shared_iff (b : Book M) (d t i x : M.obj) :
    M.mem x (shared b d t i) ↔ M.mem x (alphabet b d i) ∧ M.mem x (alphabet b t i) :=
  IU311Internal.mem_cut _ ((V.root M).mem (V.const _)) _

def Private (b : Book M) (d t i : M.obj) :=
  ∃ x, M.mem x (alphabet b d i) ∧ ¬ M.mem x (alphabet b t i)

def OnShared (b : Book M) (d t i : M.obj) (k : N M) :=
  ∀ j : N M, j < width b d i k → M.mem (letter b d i k j) (shared b d t i)

theorem onShared_iff (b : Book M) :
    OnShared b d t i k ↔ ∀ j : N M, j < width b d i k →
      M.mem (letter b d i k j) (alphabet b t i) :=
  forall_congr' fun _ => imp_congr_right fun _ =>
    (shared_iff b d t i _).trans (and_iff_right (present _ _ _ _ _))

theorem private_of_ne (b : Book M) (ne : alphabet b d i ≠ alphabet b t i) :
    Private b d t i ∨ Private b t d i := by
  apply Classical.byContradiction
  intro bad
  exact ne (M.ext _ _ fun x =>
    ⟨fun hx => Classical.byContradiction fun h' => bad (.inl ⟨x,hx,h'⟩),
     fun hx => Classical.byContradiction fun h' => bad (.inr ⟨x,hx,h'⟩)⟩)

theorem same_onShared (b : Book M) (p : SameView b d t i k l) : OnShared b d t i k :=
  (onShared_iff b).mpr fun j hj => (p.2.2 j hj).symm ▸ present _ _ _ _ _

/-- Transport an arbitrary internally finite word, even if the full alphabets differ. -/
theorem copy_word {r u : N M}
    (on : ∀ j : N M, j < lo u → M.mem (symbolAt s.P s.B s.C s.E d r (look u j))
      (Alphabet s.P s.B s.C s.E t r)) :
    ∃ v, Cross s.P s.B s.C s.E d t r u v := by
  let w := IU4101OrdinalWords.wordAt s.P s.B s.C s.E d r u
  let v := IU4101OrdinalWords.codeWord s.P s.B s.C s.E t r (lo u) w
  refine ⟨v,(lo_tab _ _).symm,?_⟩
  intro j hj
  have rd := (IU4101OrdinalWords.word_at_spec s.P s.B s.C s.E d r u).2 j.v hj
  rw [asN_v] at rd
  change _ = symbolAt s.P s.B s.C s.E t r
    (look (IU4101OrdinalWords.codeWord s.P s.B s.C s.E t r (lo u) w) j)
  rw [IU4101OrdinalWords.code_word_read hj,← rd]
  exact (IU4101OrdinalWords.first_name (rd.symm ▸ on j hj)).1

theorem view_code (b : Book M) (d t i : M.obj) {u v : Γ → N M}
    (du : Num A u) (dv : Num A v) : D A (fun x => SameView b d t i (u x) (v x)) := by
  let a := lower_view_code b.P b.L b.W b.B b.C b.E (V.const b.Pool) (V.const d) (V.const i) du
  let c := lower_view_code b.P b.L b.W b.B b.C b.E (V.const b.Pool) (V.const t) (V.const i) dv
  exact (a.lo.eq c.lo).and (cross_code b.P b.B b.C b.E d t (Num.const (rankIndex b.P i)) a.hi c.hi)

theorem rank_agreement (act : Actual s h D₀) (hd : M.mem d s.P.X) (ht : M.mem t s.P.X)
    (ia : M.mem i s.P.a) (pre : Below (bookOf s h) d t i) : agrees s h d t i := by
  have step {v : M.obj} (e : Earlier s h d t v) : agrees s h d t v := by
    by_cases z : IU4102.void v
    · rw [IU4103.emptyEq s.P.H z s.zero]
      exact ground_agreement s h act hd ht
    by_cases suc : ∃ u, IU4102.succ u v
    · obtain ⟨_,pr⟩ := suc
      exact successor_agreement s h act e pr
    obtain ⟨r,ar⟩ := rank_index_actual (P:=s.P) e.here
    have lim : Lim s (rankIndex s.P v) := ⟨ar,by rw [r]; exact ⟨z,suc⟩⟩
    have p := limit_agreement s h act lim (by rwa [r])
    rwa [r] at p
  apply step
  refine ⟨hd,ht,ia,pre,?_⟩
  intro v vi
  apply Classical.byContradiction
  intro bad
  obtain ⟨q,hq⟩ := IU823FO.sep i (agreement_code s h (V.root M) d t).neg
  have ne : q ≠ M.empty := fun e => M.empty_spec v (e ▸ (hq _).mpr ⟨vi,bad⟩)
  obtain ⟨u,uq,least⟩ := M.foundation q ne
  obtain ⟨ui,fail⟩ := (hq u).mp uq
  have ord := IU4101.leOrd s.trees.height (.inl ia)
  exact fail (step ⟨hd,ht,s.trees.height.1 _ ia _ ui,fun j ju => pre j (ord.1 _ ui _ ju),
    fun j ju => Classical.byContradiction fun no => least _ ju ((hq _).mpr ⟨ord.1 _ ui _ ju,no⟩)⟩)

theorem distinct (act : Actual s h D₀) (hd : M.mem d s.P.X) (ia : M.mem i s.P.a)
    (eq : item (bookOf s h) d i k = item (bookOf s h) d i l) : k = l :=
  self_view s h act hd ia ((rank_agreement s h act hd hd ia (fun _ _ => rfl) k l).mpr eq)

/-- Vary the visible integer beyond the largest one at any forbidden slot. -/
theorem unbounded_of_scalar (b : Book M) (d i : M.obj) (P : N M → Prop)
    (realize : ∀ m : N M, ∃ k, m ≤ lo (term b d i k) ∧ P k) (bound : N M) :
    ∃ k, bound ≤ k ∧ P k := by
  let f := fun k => lo (term b d i k)
  have inside : Inside f := graph_exists
    (lower_view_code b.P b.L b.W b.B b.C b.E (V.const b.Pool) (V.const d) (V.const i)
      (Num.norm (V.root M))).lo
  obtain ⟨k,large,p⟩ := realize (S (stack f bound))
  exact ⟨k,(IU823FO.total bound k).resolve_right fun lt =>
    nlt (ll large (stack_traces_bound inside lt)) (next _),p⟩

theorem zero_word (act : Actual s h D₀) (hd : M.mem d s.P.X) (m u : N M) :
    ∃ k, lo (term (bookOf s h) d s.z k) = cp m (lo u) ∧
      Cross s.P s.B s.C s.E d d (rankIndex s.P s.z) (hi (term (bookOf s h) d s.z k)) u := by
  let r := rankIndex s.P s.z
  obtain ⟨er,ar⟩ := rank_index_actual (P:=s.P) s.za
  let w := namesWord s.P r u
  have len : lo w = lo u := lo_tab _ _
  have pr : IU4101BottomRecords.PrintedRecord (Aligned h.p) s.z d
      (IU4101BottomWords.payload (Aligned h.p) m (lo u) (IU4101BottomRecords.wordAt s.z d w)) :=
    ⟨m,lo u,_,len ▸ (IU4101BottomRecords.word_at_is_word s.z d w).1,
      fun j hj => ⟨_,(IU4101BottomRecords.word_at_is_word s.z d w).2 _ (len.symm ▸ hj)⟩,rfl⟩
  obtain ⟨k,hk⟩ := (exact_values act.raw).2 _ |>.mpr pr
  have v := actual_zero_view s h act hd ar (er.symm ▸ s.zero) (k:=k) (m:=m) (U:=u)
  rw [er] at v
  exact ⟨k,v hk⟩

theorem zero_shared (act : Actual s h D₀) (ht : M.mem t s.P.X) :
    (∃ l, SameView (bookOf s h) d t s.z k l) ↔ OnShared (bookOf s h) d t s.z k := by
  refine ⟨fun ⟨_,p⟩ => same_onShared _ p,?_⟩
  intro on
  let b := bookOf s h
  let a := term b d s.z k
  obtain ⟨v,ev⟩ := copy_word s (d:=d) (t:=t) (r:=rankIndex s.P s.z) (u:=hi a)
    ((onShared_iff _).mp on)
  obtain ⟨l,label,word⟩ := zero_word s h act ht (lo (lo a)) v
  have len : hi (lo a) = lo (hi a) := by
    dsimp only [a,b,term,bookOf,lowerView]
    rw [ite_eq_left s.zero,bottomView,lo_cp,hi_cp,hi_cp,lo_tab]
  have eq : lo a = lo (term b t s.z l) := by
    rw [label,← ev.1,← len,IU4101DenseMixed.pair_split]
  have cross := cross_chain ev (IU4101Lock.cross_reverse word)
  exact ⟨l,eq,cross⟩

theorem zero_common_many (act : Actual s h D₀) (hd : M.mem d s.P.X) (t : M.obj) (bound : N M) :
    ∃ k, bound ≤ k ∧ OnShared (bookOf s h) d t s.z k := by
  refine unbounded_of_scalar (bookOf s h) d s.z _ ?_ bound
  intro m
  let u := cp (0 : N M) 0
  obtain ⟨k,label,word⟩ := zero_word s h act hd m u
  refine ⟨k,by rw [label]; exact cpL _ _,?_⟩
  intro j hj
  have len : width (bookOf s h) d s.z k = 0 := word.1.trans (lo_cp _ _)
  exact (lt0 j (len ▸ hj)).elim

theorem zero_private_many (act : Actual s h D₀) (hd : M.mem d s.P.X)
    (priv : Private (bookOf s h) d t s.z) (bound : N M) :
    ∃ k, bound ≤ k ∧ ¬ OnShared (bookOf s h) d t s.z k := by
  obtain ⟨x,hx,no⟩ := priv
  obtain ⟨u,rfl⟩ := (alphabet_members _ _ _ _ _ _ _).mp hx
  refine unbounded_of_scalar (bookOf s h) d s.z _ ?_ bound
  intro m
  obtain ⟨k,label,word⟩ := zero_word s h act hd m (single u)
  refine ⟨k,by rw [label]; exact cpL _ _,?_⟩
  intro on
  have len : width (bookOf s h) d s.z k = 1 := word.1.trans (single_len _)
  have lt : (0 : N M) < width (bookOf s h) d s.z k := len.symm ▸ next 0
  have eq := word.2 0 lt
  rw [single_read] at eq
  exact no (eq ▸ (onShared_iff _).mp on 0 lt)

theorem zero_siblings (m n : M.obj) : Siblings M.omega s.P.a s.L s.W s.z m n := by
  have none (k r l : M.obj) : ¬ PhysicalParent M.omega s.P.a s.L s.W s.z k r l := by
    rintro ⟨_,_,_,_,_,_,⟨_,_,_,_,sj,ni,jr⟩,_⟩
    exact s.zero r (ladderStrict s.trees.ladders ni jr (IU4103.succMem sj))
  exact fun r l => ⟨fun p => (none m r l p).elim,fun p => (none n r l p).elim⟩

theorem zero_path (act : Actual s h D₀) (hd : M.mem d s.P.X) (ht : M.mem t s.P.X) :
    SameView (bookOf s h) d t s.z k l ↔
      rawPath s.z (prepared (bookOf s h) d) k = rawPath s.z (prepared (bookOf s h) t) l :=
  (ground_agreement s h act hd ht k l).trans (zero_test s s.za s.zero
    (prepared_mem _ (native_data s h act).2 d) (prepared_mem _ (native_data s h act).2 t) k l)

#print axioms rank_agreement
#print axioms distinct
#print axioms zero_shared
#print axioms zero_common_many
#print axioms zero_private_many
#print axioms zero_path
end IU4102PreparedSplit
