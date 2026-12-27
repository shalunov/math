import IU4101OrderedTemporaryCompletion
import IU4101RecordKeyFilter

open IU16410 IU823FO IU4101ADRecoding IU4101RawPayload IU4101OrderedNumericWords
open IU4101NumericBorel IU4101TwoSortStage IU4101RecordKeyFilter IU4101LookupBank IU4102.Native Classical
noncomputable section
namespace IU4101DepthSort
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 90000000
set_option maxRecDepth 19000

def Member (w a : N M) := ∃ j : N M, j < lo w ∧ look w j = a

theorem member_code {w a : Γ → N M} (dw : Num A w) (da : Num A a) :
    IU823FO.D A (fun t => Member (w t) (a t)) := by
  let j := Num.norm (V.last A)
  exact IU823FO.D.exN ((j.lt dw.up.lo).and ((dw.up.look j).eq da.up))

theorem snoc_member (w a q : N M) : Member (snoc w a) q ↔ Member w q ∨ a = q := by
  unfold Member
  constructor
  · rintro ⟨i,hi,e⟩
    rw [snoc_len] at hi
    rcases ltS.mp hi with rfl|lt
    · rw [snoc_read_last] at e
      exact .inr e
    · rw [snoc_read_old _ _ lt] at e
      exact .inl ⟨i,lt,e⟩
  · rintro (⟨i,hi,e⟩|rfl)
    · exact ⟨i,by rw [snoc_len]; exact IU823FO.trans hi (next _),(snoc_read_old _ _ hi).trans e⟩
    · exact ⟨lo w,by rw [snoc_len]; exact next _,snoc_read_last _ _⟩

theorem append_members (u v a : N M) : Member (append u v) a ↔ Member u a ∨ Member v a := by
  let F (n : N M) := Member (appendPrefix u v n) a ↔ Member u a ∨ ∃ i : N M, i < n ∧ look v i = a
  have code : IU823FO.D (base M) (fun t => F (asN M t)) := by
    let n := Num.norm (V.root M)
    let i := Num.norm (V.last (base M))
    let right := (member_code (Num.const u) (Num.const a)).or
      (IU823FO.D.exN (r:=fun t j => j < asN M t ∧ look v j = a)
        ((i.lt n.up).and (((Num.const v).look i).eq (Num.const a))))
    let left := member_code (append_prefix_code (Num.const u) (Num.const v) n) (Num.const a)
    exact ((left.imp right).and (right.imp left)).congr (fun _ => iff_def.symm)
  apply IU823FO.D.ind (r:=F) code _ _ (lo v)
  · unfold F
    rw [append_prefix_zero]
    exact ⟨Or.inl,fun h => h.elim id (fun ⟨i,hi,_⟩ => (lt0 _ hi).elim)⟩
  · intro n hn
    unfold F
    change Member (appendPrefix u v n) a ↔ Member u a ∨ ∃ i : N M, i < n ∧ look v i = a at hn
    rw [append_prefix_succ,snoc_member,hn]
    constructor
    · rintro ((h|⟨i,hi,e⟩)|e)
      · exact .inl h
      · exact .inr ⟨i,IU823FO.trans hi (next n),e⟩
      · exact .inr ⟨n,next _,e⟩
    · rintro (h|⟨i,hi,e⟩)
      · exact .inl (.inl h)
      · rcases ltS.mp hi with rfl|lt
        · exact .inr e
        · exact .inl (.inr ⟨i,lt,e⟩)

def Sorted (key : Fn M) (w : N M) :=
  ∀ i j : N M, i < j → j < lo w → key (look w i) ≤ key (look w j)

theorem sorted_code {key : Fn M} (c : MapCode key) {w : Γ → N M} (dw : Num A w) :
    IU823FO.D A (fun t => Sorted key (w t)) := by
  apply IU823FO.D.allN
  apply IU823FO.D.allN
  let i := (Num.norm (V.last A)).up
  let j := Num.norm (V.last A.up)
  exact (i.lt j).imp ((j.lt dw.up.up.lo).imp
    ((c (dw.up.up.look i)).le (c (dw.up.up.look j))))

theorem sorted_snoc {key : Fn M} {w a : N M} (hw : Sorted key w)
    (ordered : ∀ b, Member w b → key b ≤ key a) : Sorted key (snoc w a) := by
  intro i j ij jn
  rw [snoc_len] at jn
  rcases ltS.mp jn with rfl|jn
  · rw [snoc_read_last,snoc_read_old _ _ ij]
    exact ordered _ ⟨i,ij,rfl⟩
  · rw [snoc_read_old _ _ jn,snoc_read_old _ _ (IU823FO.trans ij jn)]
    exact hw i j ij jn

def Bounded (key : Fn M) (w q : N M) :=
  ∀ a, Member w a → key a ≤ q

theorem bounded_code {key : Fn M} (c : MapCode key) {w q : Γ → N M} (dw : Num A w) (dq : Num A q) :
    IU823FO.D A (fun t => Bounded key (w t) (q t)) := by
  apply IU823FO.D.allN
  let k := Num.norm (V.last A)
  exact (member_code dw.up k).imp ((c k).le dq.up)

theorem append_constant_sorted {key : Fn M} (c : MapCode key) {u v q : N M}
    (hs : Sorted key u) (hb : Bounded key u q) (batch : ∀ a, Member v a → key a = q) :
    Sorted key (append u v) ∧ Bounded key (append u v) q := by
  let F (n : N M) := n ≤ lo v → Sorted key (appendPrefix u v n) ∧ Bounded key (appendPrefix u v n) q
  have code : IU823FO.D (base M) (fun t => F (asN M t)) := by
    let n := Num.norm (V.root M)
    let w := append_prefix_code (Num.const u) (Num.const v) n
    exact (n.le (Num.const (lo v))).imp ((sorted_code c w).and (bounded_code c w (Num.const q)))
  apply IU823FO.D.ind (r:=F) code _ _ (lo v) (.inl rfl)
  · intro _
    rw [append_prefix_zero]
    exact ⟨hs,hb⟩
  · intro n ih bound
    have less : n < lo v := Sle.mp bound
    have ke := batch (look v n) ⟨n,less,rfl⟩
    obtain ⟨a,b⟩ := ih (le_of_lt less)
    rw [append_prefix_succ]
    refine ⟨sorted_snoc a (fun k h => ke.symm ▸ b k h),fun k h => ?_⟩
    rcases (snoc_member _ _ _).mp h with old|rfl
    · exact b k old
    · exact .inl ke

def layer (key : Fn M) (w q : N M) :=
  let ix := positions (fun j => key (look w j) = q) (lo w)
  tab (lo ix) (fun i => look w (look ix i))

theorem layer_code {key : Fn M} (c : MapCode key) {w q : Γ → N M} (dw : Num A w) (dq : Num A q) :
    Num A (fun t => layer key (w t) (q t)) := by
  let i := Num.norm (V.last A)
  let ix := pos_code (p:=fun t j => key (look (w t) j) = q t) dw.lo
    ((c (dw.up.look i)).eq dq.up)
  exact ix.lo.tab (dw.up.look (ix.up.look i))

theorem layer_members {key : Fn M} (c : MapCode key) (w q a : N M) :
    Member (layer key w q) a ↔ Member w a ∧ key a = q := by
  let p (j : N M) := key (look w j) = q
  let ix := positions p (lo w)
  have pc : TestCode p := fun j => (c ((Num.const w).look j)).eq (Num.const q)
  have len : lo (layer key w q) = lo ix := lo_tab _ _
  have read (j : N M) (hj : j < lo ix) : look (layer key w q) j = look w (look ix j) :=
    look_tab (a:=fun j => look w (look ix j))
      (graph_exists ((Num.const w).look ((Num.const ix).look (Num.norm (V.root M))))) hj
  constructor
  · rintro ⟨j,h,e⟩
    have hj : j < lo ix := len ▸ h
    obtain ⟨old,hit⟩ := (member_positions pc (lo w) (look ix j)).mp ⟨j,hj,rfl⟩
    have eq := (read j hj).symm.trans e
    exact ⟨⟨_,old,eq⟩,eq ▸ hit⟩
  · rintro ⟨⟨j,h,rfl⟩,p⟩
    obtain ⟨k,hk,rk⟩ := (member_positions pc (lo w) j).mpr ⟨h,p⟩
    exact ⟨k,len.symm ▸ hk,(read k hk).trans (congrArg (look w) rk)⟩

def collect (key : Fn M) (w : N M) :=
  iter (emptyNum M) (fun d z => append z (layer key w d))

theorem collect_code {key : Fn M} (c : MapCode key) {w n : Γ → N M} (dw : Num A w) (dn : Num A n) :
    Num A (fun t => collect key (w t) (n t)) :=
  Num.iter (s:=fun t d z => append z (layer key (w t) d)) (Num.const _) dn
    (append_code (Num.norm (V.last A.up))
      (layer_code c dw.up.up (Num.norm (V.last A)).up))

theorem collect_zero {key : Fn M} (c : MapCode key) (w : N M) : collect key w 0 = emptyNum M :=
  iter_zero _ (fun d z => append_code z (layer_code c (Num.const w) d))

theorem collect_succ {key : Fn M} (c : MapCode key) (w n : N M) :
    collect key w (S n) = append (collect key w n) (layer key w n) := by
  have step : Step (fun d z => append z (layer key w d)) :=
    fun d z => append_code z (layer_code c (Num.const w) d)
  exact iter_succ _ step n

theorem collect_members {key : Fn M} (c : MapCode key) (w n a : N M) :
    Member (collect key w n) a ↔ Member w a ∧ key a < n := by
  let F (n : N M) := Member (collect key w n) a ↔ Member w a ∧ key a < n
  have code : IU823FO.D (base M) (fun t => F (asN M t)) := by
    let n := Num.norm (V.root M)
    let a' := Num.const (A:=base M) a
    let left := member_code (collect_code c (Num.const w) n) a'
    let right := (member_code (Num.const w) a').and ((c a').lt n)
    exact ((left.imp right).and (right.imp left)).congr (fun _ => iff_def.symm)
  apply IU823FO.D.ind (r:=F) code _ _ n
  · unfold F
    rw [collect_zero c]
    exact ⟨fun ⟨i,h,_⟩ => (lt0 _ ((show lo (emptyNum M) = 0 from lo_tab _ _) ▸ h)).elim,
      fun h => (lt0 _ h.2).elim⟩
  · intro n h
    unfold F
    change Member (collect key w n) a ↔ Member w a ∧ key a < n at h
    rw [collect_succ c,append_members,h,layer_members c]
    exact ⟨fun p => p.elim (fun a => ⟨a.1,ltS.mpr (.inr a.2)⟩)
      (fun a => ⟨a.1,ltS.mpr (.inl a.2)⟩),
      fun a => (ltS.mp a.2).elim (fun e => .inr ⟨a.1,e⟩) (fun e => .inl ⟨a.1,e⟩)⟩

theorem collect_sorted {key : Fn M} (c : MapCode key) (w n : N M) : Sorted key (collect key w n) := by
  apply IU823FO.D.ind (r:=fun n => Sorted key (collect key w n))
    (sorted_code c (collect_code c (Num.const w) (Num.norm (V.root M)))) _ _ n
  · intro i j _ h
    rw [collect_zero c,show lo (emptyNum M) = 0 from lo_tab _ _] at h
    exact (lt0 _ h).elim
  · intro n ih
    rw [collect_succ c]
    exact (append_constant_sorted c ih
      (fun a ha => le_of_lt ((collect_members c w n a).mp ha).2)
      (fun a ha => ((layer_members c w n a).mp ha).2)).1

def sort (key : Fn M) (w : N M) := collect key w (S (stack (fun i => key (look w i)) (lo w)))

/-- An actual internal finite reordering by increasing certified rank
depth. It retains precisely the original elements, including in
nonstandard finite words, with no external extraction or sort axiom. -/
theorem actual_sorted_roster {key : Fn M} (c : MapCode key) (w : N M) :
    Sorted key (sort key w) ∧ ∀ a, Member (sort key w) a ↔ Member w a := by
  let f (i : N M) := key (look w i)
  have fi : Inside f := graph_exists (c ((Num.const w).look (Num.norm (V.root M))))
  refine ⟨collect_sorted c _ _,fun a => (collect_members c _ _ _).trans ?_⟩
  constructor
  · exact fun e => e.1
  · intro h
    obtain ⟨j,hj,eq⟩ := h
    have b := stack_traces_bound fi hj
    change f j ≤ stack f (lo w) at b
    exact ⟨⟨j,hj,eq⟩,ltS.mpr (show key a ≤ stack f (lo w) from (congrArg key eq) ▸ b)⟩

end IU4101DepthSort
