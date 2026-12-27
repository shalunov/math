import IU4101OrdinalAlphabet

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101MarkerSpine IU4101OrdinalAlphabet IU4101TwoSortStage IU4101LimitSlotBorel
open IU4101ActualRankQueries IU4101LimitRungClasses IU4101RawPayload IU4102.Native Classical
noncomputable section
namespace IU4101MarkerOwnership
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 37000000
set_option maxRecDepth 13000
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

theorem path_eq {w z : N M} : pathValue w = pathValue z ↔
    lo w = lo z ∧ ∀ i : N M, i < lo w → look w i = look z i := by
  constructor
  · intro h
    obtain ⟨length,words⟩ := op_inj h
    have eq : lo w = lo z := N.ext length
    refine ⟨eq,fun i m => ?_⟩
    have e := (numeric_word_spec w).2 i m
    have f := (numeric_word_spec z).2 i (eq ▸ m)
    rw [words] at e
    exact N.ext (e.symm.trans f)
  · rintro ⟨length,ds⟩
    have words : numericWord w = numericWord z := by
      apply IU311Internal.On.ext (numeric_word_spec w).1 (length.symm ▸ (numeric_word_spec z).1)
      intro j hj
      let n : N M := ⟨j,IU311Internal.bounded_nat _ _ hj⟩
      have a := (numeric_word_spec w).2 n hj
      have b := (numeric_word_spec z).2 n (length ▸ hj)
      exact a.trans ((congrArg N.v (ds n hj)).trans b.symm)
    unfold pathValue
    rw [length,words]

theorem snoc_path_eq {w z r : N M} :
    pathValue (snoc w r) = pathValue (snoc z r) ↔ pathValue w = pathValue z := by
  constructor
  · intro e
    have ⟨len,ds⟩ := path_eq.mp e
    have len' : lo w = lo z := by
      rw [snoc_len,snoc_len] at len
      simpa only [pred_s] using congrArg pred len
    apply path_eq.mpr
    refine ⟨len',fun i hi => ?_⟩
    have q := ds i (by rw [snoc_len]; exact IU823FO.trans hi (next _))
    rwa [snoc_read_old _ _ hi,snoc_read_old _ _ (len' ▸ hi)] at q
  · intro e
    have ⟨len,ds⟩ := path_eq.mp e
    apply path_eq.mpr
    refine ⟨by rw [snoc_len,snoc_len,len],?_⟩
    intro i hi
    rw [snoc_len] at hi
    rcases ltS.mp hi with rfl|lt
    · rw [snoc_read_last,len,snoc_read_last]
    · rw [snoc_read_old _ _ lt,snoc_read_old _ _ (len ▸ lt)]
      exact ds _ lt

theorem head_eq_of_path {w z : N M} (wh : 0 < lo w) (e : pathValue w = pathValue z) :
    head w = head z := by
  have ⟨len,reads⟩ := path_eq.mp e
  unfold head
  rw [←len]
  exact reads _ (last_lt wh)

theorem trim_snoc_path {P : RawPlan M} {r w : N M} (h : Legal P r w) :
    pathValue (snoc (trim w) r) = pathValue w := by
  apply path_eq.mpr
  refine ⟨by rw [snoc_len,trim_len,last_succ h.nonempty],?_⟩
  intro i hi
  rw [snoc_len] at hi
  rcases ltS.mp hi with rfl|lt
  · rw [snoc_read_last,trim_len]
    exact h.ends.symm
  · rw [snoc_read_old _ _ lt]
    exact trim_read (by simpa only [trim_len] using lt)

def markName (P : RawPlan M) (s r a : N M) :=
  cp (snoc (lo (normName P s a)) r) (hi (normName P s a))

theorem mark_name_code (P : RawPlan M) {s r a : Γ → N M} (ds : Num A s) (dr : Num A r) (da : Num A a) :
    Num A (fun t => markName P (s t) (r t) (a t)) :=
  let d := norm_name_code P ds da
  (snoc_code d.lo dr).cp d.hi

def markAt (P : RawPlan M) (B C E D : M.obj) (s r a : N M) :=
  symbolAt P B C E D r (markName P s r a)

theorem mark_at_code (P : RawPlan M) (B C E : M.obj)
    {D : Γ → M.obj} {s r a : Γ → N M} (dD : V A D) (ds : Num A s) (dr : Num A r) (da : Num A a) :
    V A (fun t => markAt P B C E (D t) (s t) (r t) (a t)) :=
  symbol_at_code P B C E dD dr (mark_name_code P ds dr da)

theorem mark_read {P : RawPlan M} {B C E D : M.obj} {s r : N M}
    (sa : active P s) (ra : active P r) (move : MarkStep P s r) (a : N M) :
    markAt P B C E D s r a =
      M.ordered (pathValue (snoc (lo (normName P s a)) r))
        (leafValue P B C E D (lo (normName P s a)) (hi (normName P s a))) := by
  have valid := normalized_legal sa a
  unfold markAt markName
  rw [from_valid (snoc_legal valid ra move)]
  simp only [leafValue,origin_snoc _ _ valid.nonempty]

theorem mark_owner {P : RawPlan M} {B C E D : M.obj} {s t r : N M}
    (sa : active P s) (ta : active P t) (ra : active P r)
    (sr : MarkStep P s r) (tr : MarkStep P t r) (a b : N M)
    (h : markAt P B C E D s r a = markAt P B C E D t r b) :
    s = t ∧ symbolAt P B C E D s a = symbolAt P B C E D t b := by
  rw [mark_read sa ra sr,mark_read ta ra tr] at h
  obtain ⟨paths,leaves⟩ := op_inj h
  have p := snoc_path_eq.mp paths
  have aS := normalized_legal sa a
  have bS := normalized_legal ta b
  have heads := head_eq_of_path aS.nonempty p
  refine ⟨aS.ends.symm.trans (heads.trans bS.ends),?_⟩
  unfold symbolAt fromName
  rw [p,leaves]

theorem mark_preserves {P : RawPlan M} {B C E D : M.obj} {s r : N M}
    (sa : active P s) (ra : active P r) (sr : MarkStep P s r) {a b : N M}
    (h : symbolAt P B C E D s a = symbolAt P B C E D s b) :
    markAt P B C E D s r a = markAt P B C E D s r b := by
  unfold symbolAt fromName at h
  obtain ⟨p,l⟩ := op_inj h
  rw [mark_read sa ra sr,mark_read sa ra sr,snoc_path_eq.mpr p,l]

theorem marker_not_single {P : RawPlan M} {B C E D : M.obj} {s r : N M} (sa : active P s)
    (ra : active P r) (sr : MarkStep P s r) (a : N M) (u : M.obj) :
    markAt P B C E D s r a ≠ M.ordered (pathValue (single r)) u := by
  intro eq
  rw [mark_read sa ra sr] at eq
  have h := (path_eq.mp (op_inj eq).1).1
  rw [snoc_len,single_len] at h
  have zero : lo (lo (normName P s a)) = 0 := by
    simpa only [show (1 : N M) = S 0 from rfl,pred_s] using congrArg pred h
  exact lt0 _ (zero ▸ (normalized_legal sa a).nonempty)

def Marker (P : RawPlan M) (B C E D : M.obj) (s r : N M) (x y : M.obj) :=
  ∃ a : N M, x = symbolAt P B C E D s a ∧ y = markAt P B C E D s r a

theorem marker_code (P : RawPlan M) (B C E : M.obj)
    {D x y : Γ → M.obj} {s r : Γ → N M}
    (dD : V A D) (dx : V A x) (dy : V A y) (ds : Num A s) (dr : Num A r) :
    IU823FO.D A (fun t => Marker P B C E (D t) (s t) (r t) (x t) (y t)) := by
  apply IU823FO.D.exN
  let a := Num.norm (V.last A)
  exact (dx.up.eq (symbol_at_code P B C E dD.up ds.up a)).and
    (dy.up.eq (mark_at_code P B C E dD.up ds.up dr.up a))

def markValue (P : RawPlan M) (B C E D : M.obj) (s r : N M) (x : M.obj) :=
  pick M.empty (Marker P B C E D s r x)

theorem mark_value_code (P : RawPlan M) (B C E : M.obj)
    {D x : Γ → M.obj} {s r : Γ → N M} (dD : V A D) (dx : V A x) (ds : Num A s) (dr : Num A r) :
    V A (fun a => markValue P B C E (D a) (s a) (r a) (x a)) :=
  V.pick (V.const M.empty) (marker_code P B C E dD.up dx.up (V.last A) ds.up dr.up)

theorem marker_value {P : RawPlan M} {B C E D x y : M.obj} {s r : N M}
    (sa : active P s) (ra : active P r) (sr : MarkStep P s r) (m : Marker P B C E D s r x y) :
    markValue P B C E D s r x = y := by
  apply pick_spec m
  rintro z ⟨a,h,rfl⟩
  obtain ⟨b,h',rfl⟩ := m
  exact mark_preserves sa ra sr (h.symm.trans h')

/-- Actual injective reserved marker between two nominal alphabets.
    A different earlier owner cannot use its image at the same rank. -/
theorem marker_graph {P : RawPlan M} {B C E D : M.obj} {s r : N M}
    (sa : active P s) (ra : active P r) (sr : MarkStep P s r) :
    ∃ F, IU4102.graph F (IU4102.el (Alphabet P B C E D s)) (IU4102.el (Alphabet P B C E D r)) ∧
      IU4101.inj F ∧ ∀ x y, IU4102.val F x y ↔ Marker P B C E D s r x y := by
  have occupied (x : M.obj) (hx : M.mem x (Alphabet P B C E D s)) :
      ∃ y, Marker P B C E D s r x y := by
    obtain ⟨a,sa⟩ := (alphabet_members P B C E D s x).mp hx
    exact ⟨_,a,sa,rfl⟩
  obtain ⟨F,g,h⟩ := graph_exact (Alphabet P B C E D s) (P:=IU4102.el (Alphabet P B C E D r))
    (mark_value_code P B C E (V.const D) (V.root M) (Num.const s) (Num.const r)) (fun x hx => by
      obtain ⟨y,⟨a,z,rfl⟩⟩ := occupied x hx
      change M.mem (markValue P B C E D s r x) (Alphabet P B C E D r)
      rw [marker_value sa ra sr ⟨a,z,rfl⟩]
      exact (alphabet_members P B C E D r _).mpr ⟨markName P s r a,rfl⟩)
  have read (x y : M.obj) : IU4102.val F x y ↔ Marker P B C E D s r x y := by
    refine (h x y).trans ⟨?_,?_⟩
    · rintro ⟨hx,rfl⟩
      obtain ⟨y,m⟩ := occupied _ hx
      exact (marker_value sa ra sr m).symm ▸ m
    · rintro ⟨a,rfl,rfl⟩
      exact ⟨(alphabet_members P B C E D s _).mpr ⟨a,rfl⟩,
        (marker_value sa ra sr ⟨a,rfl,rfl⟩).symm⟩
  refine ⟨F,g,?_ ,read⟩
  intro x y z hx hy
  obtain ⟨a,xa,za⟩ := (read _ _).mp hx
  obtain ⟨b,yb,zb⟩ := (read _ _).mp hy
  exact xa.trans ((mark_owner sa sa ra sr sr a b (za.symm.trans zb)).2.trans yb.symm)

theorem separate_marker_owners {P : RawPlan M} {B C E D x u y : M.obj} {s t r : N M}
    (sa : active P s) (ta : active P t) (ra : active P r)
    (sr : MarkStep P s r) (tr : MarkStep P t r)
    (f : Marker P B C E D s r x y) (g : Marker P B C E D t r u y) :
    s = t ∧ x = u := by
  obtain ⟨a,e,za⟩ := f
  obtain ⟨b,e',zb⟩ := g
  have h := mark_owner sa ta ra sr tr a b (za.symm.trans zb)
  exact ⟨h.1,e.trans (h.2.trans e'.symm)⟩

def DummyRoot (r : N M) : M.obj :=
  M.ordered (pathValue (single r)) (M.ordered (0 : N M).v M.empty)

def ActualRoot (P : RawPlan M) (B C E D : M.obj) (r k : N M) :=
  M.ordered (pathValue (single r))
    (M.ordered (1 : N M).v (classAt C E (rank P.I r) (evaluated B (rank P.I r) D k)))

theorem shape_single {P : RawPlan M} {r w : N M} (v : Legal P r w) (h : lo w = 1) :
    pathValue w = pathValue (single r) ∧ origin w = r := by
  have eq : origin w = r := by
    simpa only [head,origin,h,show (1 : N M) = S 0 from rfl,pred_s] using v.ends
  refine ⟨path_eq.mpr ⟨by rw [single_len,h],?_⟩,eq⟩
  intro k hk
  rw [h] at hk
  rcases ltS.mp hk with rfl|bad
  · rw [single_read]
    exact eq
  · exact (lt0 _ bad).elim

/-- Literal original decomposition: a single genuine dummy and the
    genuine actual classes, followed by the disjoint markers under
    precisely the original allowed owner ranks. -/
theorem alphabet_cases {P : RawPlan M} {B C E D y : M.obj} {r : N M} (ra : active P r) :
    M.mem y (Alphabet P B C E D r) ↔
      y = DummyRoot r ∨ (∃ k : N M, y = ActualRoot P B C E D r k) ∨
        ∃ (s : N M) (x : M.obj), active P s ∧ MarkStep P s r ∧ Marker P B C E D s r x y := by
  constructor
  · intro mem
    obtain ⟨a,ay⟩ := (alphabet_members P B C E D r y).mp mem
    let w := lo (normName P r a)
    let k := hi (normName P r a)
    have v : Legal P r w := normalized_legal ra a
    have ey : y = M.ordered (pathValue w) (leafValue P B C E D w k) := ay
    by_cases len : lo w = 1
    · have ⟨pv,o⟩ := shape_single v len
      rcases casesN k with n|⟨m,n⟩
      · exact .inl (by simpa only [DummyRoot,pv,leafValue,n,ite_eq_left] using ey)
      · exact .inr (.inl ⟨m,by simpa [ActualRoot,pv,leafValue,n,o,pred_s,sn] using ey⟩)
    · have long : 0 < pred (lo w) := by
        rcases casesN (lo w) with bad|⟨m,e⟩
        · exact (lt0 _ (bad ▸ v.nonempty)).elim
        · rw [e,pred_s]
          rcases zero_le m with f|f
          · exact (len (e.trans (congrArg S f.symm))).elim
          · exact f
      let s := head (trim w)
      have ⟨v',sr⟩ := trim_legal v long
      have sa : active P s := owner_active v'
      let q := cp (trim w) k
      have qn : normName P s q = q := by
        have leg : Legal P s (lo q) := by simpa only [q,s,lo_cp] using v'
        exact ite_eq_left leg
      have em : markAt P B C E D s r q = y := by
        rw [mark_read sa ra sr,qn]
        simp only [q,lo_cp,hi_cp,trim_snoc_path v]
        rw [ey]
        unfold leafValue
        simp only [origin_trim _ long]
      exact .inr (.inr ⟨s,_,sa,sr,q,rfl,em.symm⟩)
  · rintro (rfl|⟨k,rfl⟩|⟨s,x,_,_,a,_,rfl⟩)
    · exact dummy_root ra
    · exact actual_root (B:=B) (C:=C) (E:=E) (D:=D) ra k
    · exact (alphabet_members P B C E D r _).mpr ⟨markName P s r a,rfl⟩

end IU4101MarkerOwnership
