import IU4101LimitAlphabet
import IU4101ParentedChildren

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101MarkerSpine IU4101OrdinalAlphabet IU4101TwoSortStage IU4101ActualRankQueries IU4101MarkerOwnership
open IU4101LimitAlphabet IU4101LimitActualDigits IU4101LimitMarkerDigits IU4101ParentWordLift IU4101OrdinalWords
open IU4101RawPayload IU4101LimitLocation IU4101OrderedNumericWords IU4101ParentedChildren IU4102.Native Classical
noncomputable section
namespace IU4101LimitMessages
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 62000000
set_option maxRecDepth 16000
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

/-- The original numbered ladder is monotone on its exact internal
    natural domain; this includes the native identity ladder case. -/
theorem rung_mono {P : RawPlan M} (ha : IU4102.ord P.a) {L : M.obj}
    (lad : IU4102.ladder M.omega P.a L) {C E Q W T A₀ G K M' B F' S Y p : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' S Y p P.O)
    {r : N M} (ar : active P r) (lr : IU4102.lim (rank P.I r)) {i j : N M} (ij : i ≤ j) :
    IU4102.le (rank P.I (rungIndex P L r i)) (rank P.I (rungIndex P L r j)) := by
  obtain eq|lt := ij
  · exact .inr (congrArg (fun n => rank P.I (rungIndex P L r n)) eq)
  rw [(rung_actual ha lad diagram ar lr i).2.2,(rung_actual ha lad diagram ar lr j).2.2]
  let u := rank P.I r
  have inU := active_mem ar
  let slots := diagram.toFixedBank.toFixedHardware.layout.omegaSlots u inU lr
  obtain ⟨x,g,ug,gx⟩ := (slots i.v).mpr i.ok
  obtain ⟨y,f,uf,fy⟩ := (slots j.v).mpr j.ok
  have e := IU4103.unique lad.1 ug uf
  have gy : IU4102.val g j.v y := e.symm ▸ fy
  rw [rung_read lad ⟨g,ug,gx⟩,rung_read lad ⟨g,ug,gy⟩]
  rcases lad.2 u g ug with atId|⟨_,incr,_⟩
  · have equivalent (n z : M.obj) (nz : IU4102.val g n z) : z = n :=
      IU4103.unique atId.1 nz (atId.2 n (IU4103.typed atId.1 nz).1)
    rw [equivalent _ _ gx,equivalent _ _ gy]
    exact .inl lt
  · exact .inl (incr _ _ _ _ gx gy lt)

def liftedDigit (P : RawPlan M) (L W B C E D : M.obj) (r i q j : N M) :=
  liftObj P B C E D (rungIndex P L r j) (rungIndex P L r i) (digitAt P L W B C E D r q j)

theorem lifted_digit_code (P : RawPlan M) (L W B C E : M.obj)
    {D : Γ → M.obj} {r i q j : Γ → N M} (dD : V A D) (dr : Num A r) (di : Num A i)
    (dq : Num A q) (dj : Num A j) : V A (fun x => liftedDigit P L W B C E (D x) (r x) (i x) (q x) (j x)) :=
  lift_obj_code P B C E dD (digit_at_code P L W B C E dD dr dq dj)
    (rung_index_code P L dr dj) (rung_index_code P L dr di)

theorem lifted_digit_exact {P : RawPlan M} (ha : IU4102.ord P.a) {L : M.obj}
    (lad : IU4102.ladder M.omega P.a L) {C E Q W T A₀ G K M' B F' S Y p : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' S Y p P.O)
    {D : M.obj} {r q i j : N M} (ra : active P r) (lr : IU4102.lim (rank P.I r)) (v : valid P r q) (hj : j ≤ i) :
    Lift (P:=P) B C E D (rungIndex P L r j) (rungIndex P L r i)
      (digitAt P L W B C E D r q j) (liftedDigit P L W B C E D r i q j) ∧
      M.mem (liftedDigit P L W B C E D r i q j) (Alphabet P B C E D (rungIndex P L r i)) := by
  let u := rungIndex P L r j
  let s := rungIndex P L r i
  have ua := (rung_actual ha lad diagram ra lr j).2.1
  have sa := (rung_actual ha lad diagram ra lr i).2.1
  have us := rung_mono ha lad diagram ra lr hj
  obtain ⟨a,eq⟩ := (alphabet_members P B C E D u _).mp (digit_typed ha lad diagram ra lr v j)
  have e : liftedDigit P L W B C E D r i q j = liftAt P B C E D u s a :=
    lift_obj_read ha ua sa us ⟨a,eq,rfl⟩
  exact ⟨⟨a,eq,e⟩,(alphabet_members P B C E D s _).mpr ⟨liftName P u s a,e⟩⟩

def prefixBlock (P : RawPlan M) (L W B C E D : M.obj) (r i q t : N M) :=
  tab t (fun j => nameOf P B C E D (rungIndex P L r i) (liftedDigit P L W B C E D r i q j))

theorem prefix_block_code (P : RawPlan M) (L W B C E : M.obj)
    {D : Γ → M.obj} {r i q t : Γ → N M} (dD : V A D) (dr : Num A r) (di : Num A i)
    (dq : Num A q) (dt : Num A t) : Num A (fun x => prefixBlock P L W B C E (D x) (r x) (i x) (q x) (t x)) :=
  dt.tab (name_code P B C E dD.up (rung_index_code P L dr.up di.up)
    (lifted_digit_code P L W B C E dD.up dr.up di.up dq.up (Num.norm (V.last A))))

theorem prefix_block_exact {P : RawPlan M} (ha : IU4102.ord P.a) {L : M.obj}
    (lad : IU4102.ladder M.omega P.a L) {C E Q W T A₀ G K M' B F' S Y p : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' S Y p P.O)
    {D : M.obj} {r q i t : N M} (ra : active P r) (lr : IU4102.lim (rank P.I r)) (v : valid P r q)
    (window : ∀ j : N M, j < t → j ≤ i) :
    lo (prefixBlock P L W B C E D r i q t) = t ∧
    ∀ j : N M, j < t →
      Lift (P:=P) B C E D (rungIndex P L r j) (rungIndex P L r i)
        (digitAt P L W B C E D r q j)
        (symbolAt P B C E D (rungIndex P L r i)
          (look (prefixBlock P L W B C E D r i q t) j)) := by
  refine ⟨lo_tab _ _,fun j hj => ?_⟩
  have rd : look (prefixBlock P L W B C E D r i q t) j =
      nameOf P B C E D (rungIndex P L r i) (liftedDigit P L W B C E D r i q j) :=
    look_tab (graph_exists (name_code P B C E (V.const D) (Num.const (rungIndex P L r i))
      (lifted_digit_code P L W B C E (V.const D) (Num.const r) (Num.const i) (Num.const q)
        (Num.norm (V.root M))))) hj
  obtain ⟨rel,mem⟩ := lifted_digit_exact ha lad diagram ra lr v (window j hj)
  rw [rd,←(first_name mem).1]
  exact rel

def emptyNum (M : Model.{u}) := tab (0 : N M) (fun _ => (0 : N M))

def letterBlock (P : RawPlan M) (L W B C E D : M.obj) (r i t : N M) (w : M.obj) (j : N M) :=
  prefixBlock P L W B C E D r i (readName P B C E D r (read M w j.v)) t

theorem letter_block_code (P : RawPlan M) (L W B C E : M.obj)
    {D w : Γ → M.obj} {r i t j : Γ → N M} (dD : V A D) (dw : V A w)
    (dr : Num A r) (di : Num A i) (dt : Num A t) (dj : Num A j) :
    Num A (fun x => letterBlock P L W B C E (D x) (r x) (i x) (t x) (w x) (j x)) :=
  prefix_block_code P L W B C E dD dr di
    (read_name_code P B C E dD dr (dw.rd dj.v)) dt

def messageNum (P : RawPlan M) (L W B C E D : M.obj) (r i t n : N M) (w : M.obj) :=
  iter (emptyNum M) (fun j z => append z (letterBlock P L W B C E D r i t w j)) n

theorem message_num_code (P : RawPlan M) (L W B C E : M.obj)
    {D w : Γ → M.obj} {r i t n : Γ → N M} (dD : V A D) (dw : V A w)
    (dr : Num A r) (di : Num A i) (dt : Num A t) (dn : Num A n) :
    Num A (fun x => messageNum P L W B C E (D x) (r x) (i x) (t x) (n x) (w x)) :=
  Num.iter (s:=fun x j z => append z (letterBlock P L W B C E (D x) (r x) (i x) (t x) (w x) j))
    (Num.const (emptyNum M)) dn (append_code (Num.norm (V.last A.up))
      (letter_block_code P L W B C E dD.up.up dw.up.up dr.up.up di.up.up dt.up.up (Num.norm (V.last A)).up))

theorem message_zero (P : RawPlan M) (L W B C E D : M.obj) (r i t : N M) (w : M.obj) :
    messageNum P L W B C E D r i t 0 w = emptyNum M := by
  unfold messageNum
  have d : Step (fun j z => append z (letterBlock P L W B C E D r i t w j)) :=
    fun dj dz => append_code dz
      (letter_block_code P L W B C E (V.const D) (V.const w) (Num.const r) (Num.const i) (Num.const t) dj)
  exact iter_zero _ d

theorem message_succ (P : RawPlan M) (L W B C E D : M.obj) (r i t j : N M) (w : M.obj) :
    messageNum P L W B C E D r i t (IU823FO.S j) w =
      append (messageNum P L W B C E D r i t j w) (letterBlock P L W B C E D r i t w j) := by
  unfold messageNum
  have d : Step (fun j z => append z (letterBlock P L W B C E D r i t w j)) :=
    fun dj dz => append_code dz
      (letter_block_code P L W B C E (V.const D) (V.const w) (Num.const r) (Num.const i) (Num.const t) dj)
  exact iter_succ _ d j

/-- Earlier whole per-letter blocks survive, in order, in every longer
    internal fold. This is not a family supplied as an extra hypothesis. -/
theorem message_initial (P : RawPlan M) (L W B C E D : M.obj) (r i t : N M) (w : M.obj)
    {k n : N M} (kn : k ≤ n) :
    Initial (messageNum P L W B C E D r i t k w) (messageNum P L W B C E D r i t n w) := by
  let h := fun n : N M => k ≤ n →
    Initial (messageNum P L W B C E D r i t k w) (messageNum P L W B C E D r i t n w)
  have code : IU823FO.D (base M) (fun x => h (asN M x)) := by
    let d := Num.norm (V.root M)
    exact ((Num.const k).le d).imp
      (initial_code (Num.const (messageNum P L W B C E D r i t k w))
        (message_num_code P L W B C E (V.const D) (V.const w) (Num.const r) (Num.const i) (Num.const t) d))
  apply IU823FO.D.ind (r:=h) code _ _ n kn
  · intro z
    rcases z with e|m
    · rw [e]
      exact initial_refl _
    · exact (lt0 _ m).elim
  · intro j ih kj
    rcases kj with e|m
    · rw [e]
      exact initial_refl _
    · rw [message_succ]
      exact initial_trans (ih (ltS.mp m)) (append_left _ _)

/-- The whole model-finite row at this original rung contains, in order,
    all lifted prefixes of the genuine chosen limit letters. The exact
    prior offset is the length of the earlier block fold. -/
theorem message_reads {P : RawPlan M} (ha : IU4102.ord P.a) {L : M.obj}
    (lad : IU4102.ladder M.omega P.a L) {C E Q W T A₀ G K M' B F' S Y p : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' S Y p P.O)
    {D w : M.obj} {r i t n : N M} (ra : active P r) (lr : IU4102.lim (rank P.I r))
    (hw : Word (Alphabet P B C E D r) n w) (window : ∀ j : N M, j < t → j ≤ i)
    {k j : N M} (hk : k < n) (hj : j < t) :
    Lift (P:=P) B C E D (rungIndex P L r j) (rungIndex P L r i)
      (digitAt P L W B C E D r (readName P B C E D r (read M w k.v)) j)
      (symbolAt P B C E D (rungIndex P L r i)
        (look (messageNum P L W B C E D r i t n w) (plus (lo (messageNum P L W B C E D r i t k w)) j))) := by
  let x := messageNum P L W B C E D r i t k w
  let b := letterBlock P L W B C E D r i t w k
  have v := (read_name_spec ra lr (hw.2 k.v hk)).1.1
  have r0 := prefix_block_exact ha lad diagram (D:=D) ra lr v window
  have hb : j < lo b := r0.1.symm ▸ hj
  have bound : plus (lo x) j < lo (append x b) :=
    (append_length x b).symm ▸ plus_strict_right (lo x) hb
  have succ_le : IU823FO.S k ≤ n := by
    rcases casesN n with z|⟨m,e⟩
    · exact (lt0 _ (z ▸ hk)).elim
    · rw [e] at hk ⊢
      rcases ltS.mp hk with h|h
      · exact .inl (congrArg IU823FO.S h)
      · exact le_of_lt (succ_lt_succ h)
  have e := (message_initial P L W B C E D r i t w succ_le).2
    (plus (lo x) j) ((message_succ P L W B C E D r i t k w).symm ▸ bound)
  rw [message_succ] at e
  rw [e,append_read_right x b hb]
  exact r0.2 j hj


def mainWord (P : RawPlan M) (L W B C E D : M.obj) (r i t n : N M) (w : M.obj) :=
  wordAt P B C E D (rungIndex P L r i) (messageNum P L W B C E D r i t n w)

theorem main_word_code (P : RawPlan M) (L W B C E : M.obj)
    {D w : Γ → M.obj} {r i t n : Γ → N M} (dD : V A D) (dw : V A w)
    (dr : Num A r) (di : Num A i) (dt : Num A t) (dn : Num A n) :
    V A (fun x => mainWord P L W B C E (D x) (r x) (i x) (t x) (n x) (w x)) :=
  word_at_code P B C E dD (rung_index_code P L dr di) (message_num_code P L W B C E dD dw dr di dt dn)

theorem main_word_typed (P : RawPlan M) (L W B C E D : M.obj) (r i t n : N M) (w : M.obj) :
    Word (Alphabet P B C E D (rungIndex P L r i)) (lo (messageNum P L W B C E D r i t n w))
      (mainWord P L W B C E D r i t n w) :=
  (word_at_spec P B C E D (rungIndex P L r i) (messageNum P L W B C E D r i t n w)).1

end IU4101LimitMessages
