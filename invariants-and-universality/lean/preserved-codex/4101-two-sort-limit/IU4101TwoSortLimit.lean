import IU4101TwoSortRun

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101TwoSortStage IU4101TwoSortRun IU4101RectangleGuard IU4101InternalEnumeration
open IU4101BottomRecords IU4101FirstSuccessorRecords IU4101TwoSortSemantics IU4101TwoSortCoverage
open IU4102.Native Classical
noncomputable section
namespace IU4101TwoSortLimit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 9500
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

private theorem row_code {B n x : Γ → M.obj} (dB : V A B) (dn : V A n) (dx : V A x) :
    IU823FO.D A (fun t => IU4102.row (B t) (n t) (x t)) := by
  apply IU823FO.D.congr (p:=fun t => ∃ U, M.atPair (B t) (n t) U ∧ M.mem (x t) U)
  · apply IU823FO.D.ex
    exact ((dn.up.ord (V.last A)).mem dB.up).and (dx.up.mem (V.last A))
  · intro t
    unfold IU4102.row
    exact exists_congr fun _ => and_congr_left' (val_iff _ _ _).symm

private theorem row_at_code (e : Params M) {r : Fn M} (rd : Inside r) {n : Γ → N M}
    (dn : Num A n) {x : Γ → M.obj} (dx : V A x) :
    IU823FO.D A (fun t => IU4102.row e.B (stageRow (r (n t))).v (x t)) :=
  row_code (V.const e.B) ((FnV.fixed rd).call dn).hi.hi.lo.v dx

theorem row_chain (e : Params M) {tar : Fn M} (ht : Inside tar) (v : N M)
    (steps : ∀ n : N M, Transition e tar n (run e tar v n) (run e tar v (S n)))
    {i j : N M} (le : i ≤ j) (x : M.obj) :
    IU4102.row e.B (stageRow (run e tar v j)).v x →
      IU4102.row e.B (stageRow (run e tar v i)).v x := by
  apply IU823FO.D.ind (r:=fun j => i ≤ j → IU4102.row e.B (stageRow (run e tar v j)).v x →
      IU4102.row e.B (stageRow (run e tar v i)).v x) _ _ _ j le
  · have ru := run_inside e ht v
    let j := Num.norm (V.root M)
    exact ((Num.const i).le j).imp ((row_at_code e ru j (V.const x)).imp
      (row_at_code e ru (Num.const i) (V.const x)))
  · rintro (rfl|lt)
    · exact id
    · exact (lt0 i lt).elim
  · intro n ih h rn
    rcases h with rfl|lt
    · exact rn
    · exact ih (ltS.mp lt) (((steps n).2.2.2.2.2.2.2.2 x rn).1)

theorem initial_chain (e : Params M) {tar : Fn M} (ht : Inside tar) (v : N M)
    (steps : ∀ n : N M, Transition e tar n (run e tar v n) (run e tar v (S n)))
    {i j : N M} (le : i ≤ j) :
    Initial (stageL (run e tar v i)) (stageL (run e tar v j)) ∧
      Initial (stageU (run e tar v i)) (stageU (run e tar v j)) := by
  apply IU823FO.D.ind (r:=fun j => i ≤ j → Initial (stageL (run e tar v i)) (stageL (run e tar v j)) ∧
    Initial (stageU (run e tar v i)) (stageU (run e tar v j))) _ _ _ j le
  · let n := Num.norm (V.root M)
    let r := FnV.fixed (A:=base M) (run_inside e ht v)
    let a := r.call (Num.const i)
    let b := r.call n
    exact ((Num.const i).le n).imp ((initial_code a.lo b.lo).and (initial_code a.hi.lo b.hi.lo))
  · rintro (rfl|lt)
    · exact ⟨initial_refl _,initial_refl _⟩
    · exact (lt0 i lt).elim
  · intro n ih h
    rcases h with rfl|lt
    · exact ⟨initial_refl _,initial_refl _⟩
    · obtain ⟨p,q⟩ := ih (ltS.mp lt)
      exact ⟨initial_trans p (steps n).2.1,initial_trans q (steps n).2.2.1⟩

def diagonalN (e : Params M) (tar : Fn M) (v : N M) (j : N M) :=
  naturalPayload (image e (run e tar v (S (S j)))) e.P.I e.P.L j

def diagonalBit (e : Params M) (tar : Fn M) (v : N M) (j : N M) :=
  bit (binaryPayload (image e (run e tar v (S (S j)))) e.P.I e.P.B) j

theorem diagonal_n_inside (e : Params M) {tar : Fn M} (ht : Inside tar) (v : N M) :
    Inside (diagonalN e tar v) := by
  apply graph_exists
  let j := Num.norm (V.root M)
  exact (natural_payload_code (image_code e ((FnV.fixed (run_inside e ht v)).call j.s.s))
    (V.const e.P.I) (V.const e.P.L)).call j

theorem diagonal_bit_inside (e : Params M) {tar : Fn M} (ht : Inside tar) (v : N M) :
    Inside (diagonalBit e tar v) := by
  apply graph_exists
  let j := Num.norm (V.root M)
  exact (binary_payload_code (image_code e ((FnV.fixed (run_inside e ht v)).call j.s.s))
    (V.const e.P.I) (V.const e.P.B)).bit.call j

def limit (e : Params M) (tar : Fn M) (v : N M) :=
  rebuild e.P.a e.P.I e.P.B e.P.L (graphOf (diagonalN e tar v)) (tape (diagonalBit e tar v))

theorem limit_in_X (e : Params M) (tar : Fn M) (v : N M) : M.mem (limit e tar v) e.P.X :=
  (e.P.raw _).mpr (rebuilt_maps _ _ _ _ _ _)

theorem limit_agrees (e : Params M) {tar : Fn M} (ht : Inside tar) (v : N M)
    (st : ∀ n, Legal e (run e tar v n))
    (steps : ∀ n : N M, Transition e tar n (run e tar v n) (run e tar v (S n)))
    (hL : HasPaths e.P → Unbounded e.P.L) (n : N M) :
    Agree e.P (HasPaths e.P) (image e (run e tar v (S n))) (limit e tar v) n := by
  have earlier (j : N M) (jh : j < n) : S (S j) ≤ S n := by
    rcases casesN n with rfl|⟨i,rfl⟩
    · exact (lt0 j jh).elim
    · exact monoS (monoS (ltS.mp jh))
  have two (i : N M) (ih : i < n) :
      Agree e.P (HasPaths e.P) (image e (run e tar v (S (S i)))) (image e (run e tar v (S n))) (S i) := by
    have r := row_chain e ht v steps (earlier i ih) _ (st (S n)).2
    exact (steps (S i)).2.2.2.2.2.2.2.1.2 _ r
  constructor
  · intro hp j jh
    unfold limit
    rw [rebuilt_natural _ e.P.index e.P.one (hL hp) (fun a => (e.P.classes a).2),
      (diagonal_n_inside e ht v).graph.fun_eq]
    exact ((two j jh).1 hp j (next j)).symm
  · intro j jh
    unfold limit
    rw [rebuilt_binary _ e.P.index e.P.one e.P.bi (fun a => (e.P.classes a).1),
      (diagonal_bit_inside e ht v).bit_tape]
    have b : IU823FO.bool (diagonalBit e tar v j) = diagonalBit e tar v j :=
      bit_bool (binaryPayload (image e (run e tar v (S (S j)))) e.P.I e.P.B) j
    rw [b]
    exact ((two j jh).2 j (next j)).symm

/-- The actual physical limit inhabits every forcing row in the original
    fusion, not just the external intersection of their abstract names. -/
theorem limit_in_row (e : Params M) {C K : M.obj} (basis : Refined e.P C e.B)
    (raw : IU311Internal.Raw M e.p K) (za : M.mem e.z e.P.a) (sa : M.mem e.s e.P.a)
    (zv : IU4102.void e.z) (one : IU4102.succ e.z e.s)
    {tar : Fn M} (ht : Inside tar) (v : N M)
    (st : ∀ n, Legal e (run e tar v n))
    (steps : ∀ n : N M, Transition e tar n (run e tar v n) (run e tar v (S n)))
    (hL : HasPaths e.P → Unbounded e.P.L) (i : N M) :
    IU4102.row e.B (stageRow (run e tar v i)).v (limit e tar v) := by
  obtain ⟨n,control⟩ := finite_control e.P basis (HasPaths e.P) (fun h => h) hL
    (stageRow (run e tar v i))
  let j := cp i n
  apply (control (image e (run e tar v (S j))) (limit e tar v)
    (image_raw e raw za sa zv one _) (limit_in_X e tar v)
    (agree_mono e.P _ (cpR i n) (limit_agrees e ht v st steps hL j))).mp
  exact row_chain e ht v steps (ll (cpL i n) (le_of_lt (next j))) _ (st (S j)).2

theorem limit_in_core (e : Params M) {C K G c D Q : M.obj}
    (basis : Refined e.P C e.B) (bank : RowBank e.P e.B e.z G c D e.U Q)
    (raw : IU311Internal.Raw M e.p K) (za : M.mem e.z e.P.a) (sa : M.mem e.s e.P.a)
    (zv : IU4102.void e.z) (one : IU4102.succ e.z e.s)
    {tar : Fn M} (ht : Inside tar) (v : N M)
    (st : ∀ n, Legal e (run e tar v n))
    (steps : ∀ n : N M, Transition e tar n (run e tar v n) (run e tar v (S n)))
    (hL : HasPaths e.P → Unbounded e.P.L) : M.mem (limit e tar v) D := by
  apply (bank.exact_core _ (limit_in_X e tar v)).mpr
  intro i
  exact ((steps i).2.2.2.2.2.2.2.2 _ (limit_in_row e basis raw za sa zv one ht v st steps hL (S i))).2

def finalLower (e : Params M) (tar : Fn M) (v : N M) (i : N M) :=
  look (stageL (run e tar v (S (S i)))) i

def finalUpper (e : Params M) (tar : Fn M) (v : N M) (i : N M) :=
  look (stageU (run e tar v (S (S i)))) i

theorem final_lower_inside (e : Params M) {tar : Fn M} (ht : Inside tar) (v : N M) :
    Inside (finalLower e tar v) := by
  let j := Num.norm (V.root M)
  exact graph_exists (((FnV.fixed (run_inside e ht v)).call j.s.s).lo.look j)

theorem final_upper_inside (e : Params M) {tar : Fn M} (ht : Inside tar) (v : N M) :
    Inside (finalUpper e tar v) := by
  let j := Num.norm (V.root M)
  exact graph_exists (((FnV.fixed (run_inside e ht v)).call j.s.s).hi.lo.look j)

theorem final_lower_read (e : Params M) {tar : Fn M} (ht : Inside tar) (v : N M)
    (steps : ∀ n : N M, Transition e tar n (run e tar v n) (run e tar v (S n)))
    {i j : N M} (h : j < lo (stageL (run e tar v i))) :
    finalLower e tar v j = look (stageL (run e tar v i)) j := by
  let k := S (S j)
  let m := cp i k
  have a := (initial_chain e ht v steps (cpL i k)).1.2 j h
  have b := (initial_chain e ht v steps (cpR i k)).1.2 j (tll (next j) ((steps (S j)).2.2.2.1))
  change look (stageL (run e tar v k)) j = _
  exact b.symm.trans a

theorem final_upper_read (e : Params M) {tar : Fn M} (ht : Inside tar) (v : N M)
    (steps : ∀ n : N M, Transition e tar n (run e tar v n) (run e tar v (S n)))
    {i j : N M} (h : j < lo (stageU (run e tar v i))) :
    finalUpper e tar v j = look (stageU (run e tar v i)) j := by
  let k := S (S j)
  have a := (initial_chain e ht v steps (cpL i k)).2.2 j h
  have b := (initial_chain e ht v steps (cpR i k)).2.2 j (tll (next j) ((steps (S j)).2.2.2.2.1))
  change look (stageU (run e tar v k)) j = _
  exact b.symm.trans a

theorem final_lower_complete (e : Params M) {tar : Fn M} (ht : Inside tar) (v : N M)
    (steps : ∀ n : N M, Transition e tar n (run e tar v n) (run e tar v (S n))) :
    LowerComplete (IU4101LookupPoolAlignment.Aligned e.p) e.z e.x (finalLower e tar v) := by
  intro x
  rw [← output_range]
  constructor
  · rintro ⟨j,e'⟩
    exact ⟨_,e'.trans ((output_stream_spec _ _ _).2 _).symm⟩
  · rintro ⟨j,e'⟩
    obtain ⟨k,ki,eq⟩ := (steps j).2.2.2.2.2.1
    refine ⟨k,?_⟩
    rw [final_lower_read e ht v steps ki,eq]
    exact e'.trans ((output_stream_spec _ _ _).2 _)

theorem final_upper_complete (e : Params M) {tar : Fn M} (ht : Inside tar) (v : N M)
    (st : ∀ n, Legal e (run e tar v n))
    (steps : ∀ n : N M, Transition e tar n (run e tar v n) (run e tar v (S n)))
    (co : UpperComplete e.z e.s e.x tar) :
    UpperComplete e.z e.s e.x (finalUpper e tar v) := by
  intro x
  constructor
  · rintro ⟨j,rfl⟩
    exact packed_valid_exact _ _ _ _ ((st (S (S j))).1.upper_valid j
      (tll (next j) ((steps (S j)).2.2.2.2.1)))
  · intro xR
    obtain ⟨j,rfl⟩ := (co x).mpr xR
    obtain ⟨k,kt,ke⟩ := (steps j).2.2.2.2.2.2.1
    refine ⟨k,?_⟩
    rw [final_upper_read e ht v steps kt,ke]

end IU4101TwoSortLimit
