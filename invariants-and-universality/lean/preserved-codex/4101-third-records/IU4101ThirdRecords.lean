import IU4101ThirdProfile
import IU4101FirstSuccessorRecords

open IU16410 IU823FO IU4101ADRecoding IU4101ThirdAlphabet IU4101FirstSuccessorAlphabet
open IU4101FirstSuccessorRecords IU4101ThirdProfile Classical
noncomputable section
namespace IU4101TypedWords
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 23000000
set_option maxRecDepth 9800
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def LinearCode (f : N M → M.obj) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {k : Γ → N M}, Num A k → V A (fun t => f (k t))

def word (f : N M → M.obj) (v : N M) :=
  IU311Internal.tab M (lo v).v (fun j => f (look v (asN M j)))

theorem word_spec (f : N M → M.obj) (df : LinearCode f) (v : N M) :
    WordOn (fun e => ∃ k, e = f k) (lo v) (word f v) ∧
    ∀ j, M.mem j (lo v).v → read M (word f v) j = f (look v (asN M j)) := by
  have s := IU311Internal.tab_spec (lo v).v
    (df ((Num.const v).look (Num.norm (V.root M))))
  exact ⟨⟨s.1,fun j hj => ⟨_,s.2 _ hj⟩⟩,s.2⟩

def locate (f : N M → M.obj) (x : M.obj) := pick 0 (TraceP.Least (fun k => x = f k))

theorem locate_code (f : N M → M.obj) (df : LinearCode f) {x : Γ → M.obj} (dx : V A x) :
    Num A (fun t => locate f (x t)) := by
  unfold locate TraceP.Least
  apply Num.pick
  let k := Num.norm (V.last A)
  apply IU823FO.D.and (dx.up.eq (df k))
  apply IU823FO.D.allN
  let j := Num.norm (V.last A.up)
  exact (j.lt k.up).imp (dx.up.up.eq (df j)).neg

theorem locate_read (f : N M → M.obj) (df : LinearCode f) {x : M.obj} (h : ∃ i, x = f i) :
    x = f (locate f x) := by
  obtain ⟨k,hk⟩ := TraceP.least_exists ((V.const x).eq (df (Num.norm (V.root M)))) h
  have e : locate f x = k :=
    pick_spec hk (fun _ h' => anti (TraceP.Least.le h' hk.1) (TraceP.Least.le hk h'.1))
  exact e.symm ▸ hk.1

theorem word_complete (f : N M → M.obj) (df : LinearCode f) {n : N M} {w : M.obj}
    (h : WordOn (fun e => ∃ k, e = f k) n w) :
    ∃ v, lo v = n ∧ word f v = w := by
  let src (j : N M) := locate f (read M w j.v)
  have inside : Inside src := graph_exists (locate_code f df ((V.const w).rd (Num.norm (V.root M)).v))
  let v := tab n src
  have len : lo v = n := lo_tab _ _
  refine ⟨v,len,?_⟩
  apply IU311Internal.On.ext (len ▸ (word_spec f df v).1.1) h.1
  intro j hj
  let k : N M := ⟨j,IU311Internal.bounded_nat n j hj⟩
  rw [(word_spec f df v).2 _ (len.symm ▸ hj),show asN M j = k from asN_v k]
  change f (look (tab n src) k) = read M w j
  rw [look_tab inside hj]
  exact (locate_read f df (h.2 _ hj)).symm

end IU4101TypedWords

namespace IU4101ThirdRecords
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 24000000
set_option maxRecDepth 9800
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
open IU4101TypedWords

def upperWord2 (z i j D : M.obj) := word (symbol2At z i j D)

theorem upper2_code {z i j D : Γ → M.obj} (dz : V A z) (di : V A i) (dj : V A j)
    (dd : V A D) {p : Γ → N M} (dp : Num A p) :
    V A (fun t => upperWord2 (z t) (i t) (j t) (D t) (p t)) :=
  IU311Internal.vTab dp.lo.v (symbol2_at_code dz.up di.up dj.up dd.up (dp.up.look (Num.norm (V.last A))))

theorem upper2_spec (z i j D : M.obj) (w : N M) :
    WordOn (Symbol2 z i j D) (lo w) (upperWord2 z i j D w) ∧
    ∀ a, M.mem a (lo w).v → read M (upperWord2 z i j D w) a = symbol2At z i j D (look w (asN M a)) := by
  obtain ⟨h,r⟩ := word_spec (symbol2At z i j D)
    (fun dk => symbol2_at_code (V.const z) (V.const i) (V.const j) (V.const D) dk) w
  exact ⟨⟨h.1,fun a ha => (symbol2_enumerates _ _ _ _ _).mp (h.2 a ha)⟩,r⟩

theorem upper2_complete {z i j D w : M.obj} {n : N M} (h : WordOn (Symbol2 z i j D) n w) :
    ∃ v : N M, lo v = n ∧ upperWord2 z i j D v = w :=
  word_complete (symbol2At z i j D) (fun dk => symbol2_at_code (V.const z) (V.const i) (V.const j)
    (V.const D) dk) ⟨h.1,fun a ha => (symbol2_enumerates _ _ _ _ _).mpr (h.2 a ha)⟩

def Triple2 (z i j D p : M.obj) :=
  ∃ k : M.obj, ∃ t n : N M, ∃ w : M.obj, Symbol z i D k ∧ WordOn (Symbol2 z i j D) n w ∧
    p = M.ordered k (M.ordered t.v w)

def triple2At (z i j D : M.obj) (k : N M) :=
  M.ordered (symbolAt z i D (lo k)) (M.ordered (lo (hi k)).v (upperWord2 z i j D (hi (hi k))))

theorem triple2_at_code {z i j D : Γ → M.obj} (dz : V A z) (di : V A i) (dj : V A j)
    (dd : V A D) {k : Γ → N M} (dk : Num A k) :
    V A (fun t => triple2At (z t) (i t) (j t) (D t) (k t)) :=
  (symbol_at_code dz di dd dk.lo).ord (dk.hi.lo.v.ord (upper2_code dz di dj dd dk.hi.hi))

theorem triple2_enumerates (z i j D e : M.obj) :
    (∃ k : N M, e = triple2At z i j D k) ↔ Triple2 z i j D e := by
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨_,lo (hi k),lo (hi (hi k)),_,
      (exact_symbol_alphabet _ _ _ _).mp ⟨lo k,rfl⟩,(upper2_spec z i j D _).1,rfl⟩
  · rintro ⟨k,t,n,w,ks,hw,rfl⟩
    obtain ⟨v,_,rfl⟩ := upper2_complete hw
    obtain ⟨u,rfl⟩ := (exact_symbol_alphabet _ _ _ _).mpr ks
    exact ⟨cp u (cp t v),by simp [triple2At]⟩

def tripleWord2 (z i j D : M.obj) := word (triple2At z i j D)

theorem triple_word2_code {z i j D : Γ → M.obj} (dz : V A z) (di : V A i) (dj : V A j)
    (dd : V A D) {p : Γ → N M} (dp : Num A p) :
    V A (fun t => tripleWord2 (z t) (i t) (j t) (D t) (p t)) :=
  IU311Internal.vTab dp.lo.v (triple2_at_code dz.up di.up dj.up dd.up (dp.up.look (Num.norm (V.last A))))

theorem triple_word2_spec (z i j D : M.obj) (w : N M) :
    WordOn (Triple2 z i j D) (lo w) (tripleWord2 z i j D w) ∧
    ∀ a, M.mem a (lo w).v → read M (tripleWord2 z i j D w) a = triple2At z i j D (look w (asN M a)) := by
  obtain ⟨h,r⟩ := word_spec (triple2At z i j D)
    (fun dk => triple2_at_code (V.const z) (V.const i) (V.const j) (V.const D) dk) w
  exact ⟨⟨h.1,fun a ha => (triple2_enumerates _ _ _ _ _).mp (h.2 a ha)⟩,r⟩

theorem triple_word2_complete {z i j D w : M.obj} {n : N M} (h : WordOn (Triple2 z i j D) n w) :
    ∃ v : N M, lo v = n ∧ tripleWord2 z i j D v = w :=
  word_complete (triple2At z i j D) (fun dk => triple2_at_code (V.const z) (V.const i) (V.const j)
    (V.const D) dk) ⟨h.1,fun a ha => (triple2_enumerates _ _ _ _ _).mpr (h.2 a ha)⟩

/-- The printed finite words and distinct preceding keys at rank two,
    with the genuine tagged alphabet on each of the original two ranks. -/
def Record2 (z i j D r : M.obj) :=
  ∃ m n l : N M, ∃ a b : M.obj, WordOn (Symbol2 z i j D) n a ∧
    WordOn (Triple2 z i j D) l b ∧ KeyDistinct l b ∧ r = M.ordered m.v (M.ordered a b)

def packed2 (z i j D : M.obj) (w : N M) :=
  M.ordered (lo w).v (M.ordered (upperWord2 z i j D (lo (hi w))) (tripleWord2 z i j D (hi (hi w))))

def Valid2 (z i j D : M.obj) (w : N M) :=
  KeyDistinct (lo (hi (hi w))) (tripleWord2 z i j D (hi (hi w)))

theorem packed2_code {z i j D : Γ → M.obj} (dz : V A z) (di : V A i) (dj : V A j)
    (dd : V A D) {w : Γ → N M} (dw : Num A w) :
    V A (fun t => packed2 (z t) (i t) (j t) (D t) (w t)) :=
  dw.lo.v.ord ((upper2_code dz di dj dd dw.hi.lo).ord (triple_word2_code dz di dj dd dw.hi.hi))

theorem valid2_code {z i j D : Γ → M.obj} (dz : V A z) (di : V A i) (dj : V A j)
    (dd : V A D) {w : Γ → N M} (dw : Num A w) :
    IU823FO.D A (fun t => Valid2 (z t) (i t) (j t) (D t) (w t)) :=
  key_distinct_code dw.hi.hi.lo (triple_word2_code dz di dj dd dw.hi.hi)

theorem packed2_valid (z i j D : M.obj) (w : N M) :
    Valid2 z i j D w → Record2 z i j D (packed2 z i j D w) :=
  fun h => ⟨lo w,lo (lo (hi w)),lo (hi (hi w)),_,_,(upper2_spec _ _ _ _ _).1,
    (triple_word2_spec _ _ _ _ _).1,h,rfl⟩

theorem packed2_complete {z i j D r : M.obj} (h : Record2 z i j D r) :
    ∃ w : N M, Valid2 z i j D w ∧ r = packed2 z i j D w := by
  obtain ⟨m,n,l,a,b,ha,hb,keys,rfl⟩ := h
  obtain ⟨u,lu,rfl⟩ := upper2_complete ha
  obtain ⟨v,lv,rfl⟩ := triple_word2_complete hb
  exact ⟨cp m (cp u v),by simpa only [Valid2,hi_cp,lv] using keys,by simp [packed2]⟩

end IU4101ThirdRecords
