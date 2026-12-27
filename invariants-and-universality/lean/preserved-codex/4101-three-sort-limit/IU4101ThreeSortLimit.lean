import IU4101ThreeSortRun

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload IU4101SignedBasis
open IU4101TwoSortStage IU4101TwoSortCoverage IU4101RectangleGuard IU4101InternalEnumeration
open IU4101BottomRecords IU4101FirstSuccessorRecords IU4101ThreeSortStage IU4101ThreeSortRun IU4101ThreeSortJoint
open IU4101ThirdRecords IU4101LookupPoolAlignment IU4102.Native Classical
noncomputable section
namespace IU4101ThreeSortLimit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 18000000
set_option maxRecDepth 9500
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def Steps (e : Params M) (x : M.obj) (v : N M) :=
  ∀ n, Transition e x n (run e x v n) (run e x v (S n))

theorem inherits {e : Params M} {x : M.obj} {n v w : N M} (h : Transition e x n v w)
    (p : M.obj) (hp : IU4102.row e.B (signedRow w).v p) :
    IU4102.row e.B (signedRow v).v p ∧ M.mem p (read M e.O n.v) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,cur⟩ := h
  exact cur p hp

theorem locks {e : Params M} {x : M.obj} {n v w : N M} (h : Transition e x n v w) :
    Secures (P:=e.P) e.B (image e x w) (HasPaths e.P) n (signedRow w) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hl,_⟩ := h
  exact hl

theorem lengths {e : Params M} {x : M.obj} {n v w : N M} (h : Transition e x n v w) :
    n ≤ lo (frontL w) ∧ n ≤ lo (frontU w) ∧ n ≤ lo (frontT w) := by
  obtain ⟨_,_,_,_,a,b,c,_,_,_,_,_⟩ := h
  exact ⟨a,b,c⟩

theorem initials {e : Params M} {x : M.obj} {n v w : N M} (h : Transition e x n v w) :
    Initial (frontL v) (frontL w) ∧ Initial (frontU v) (frontU w) ∧ Initial (frontT v) (frontT w) := by
  obtain ⟨_,a,b,c,_,_,_,_,_,_,_,_⟩ := h
  exact ⟨a,b,c⟩

theorem covered {e : Params M} {x : M.obj} {n v w : N M} (h : Transition e x n v w) :
    Occurs (outputAt (Aligned e.p) e.z x) (frontL w) n ∧
    Occurs (packedRecord e.z e.i x) (frontU w) (midTarget e.z e.i x n) ∧
    Occurs (packed2 e.z e.i e.j x) (frontT w) (topTarget e.z e.i e.j x n) := by
  obtain ⟨_,_,_,_,_,_,_,a,b,c,_,_⟩ := h
  exact ⟨a,b,c⟩

private theorem row_at_code (e : Params M) {r : Fn M} (rd : Inside r) {n : Γ → N M}
    (dn : Num A n) {x : Γ → M.obj} (dx : V A x) :
    IU823FO.D A (fun t => IU4102.row e.B (signedRow (r (n t))).v (x t)) :=
  row_code (V.const e.B) ((FnV.fixed rd).call dn).hi.hi.hi.lo.v dx

theorem row_chain (e : Params M) {x : M.obj} {v : N M}
    (steps : Steps e x v) {i j : N M} (le : i ≤ j) (b : M.obj) :
    IU4102.row e.B (signedRow (run e x v j)).v b →
      IU4102.row e.B (signedRow (run e x v i)).v b := by
  apply IU823FO.D.ind (r:=fun j => i ≤ j → IU4102.row e.B (signedRow (run e x v j)).v b →
      IU4102.row e.B (signedRow (run e x v i)).v b) _ _ _ j le
  · have ru := run_inside e x v
    let j := Num.norm (V.root M)
    exact ((Num.const i).le j).imp ((row_at_code e ru j (V.const b)).imp
      (row_at_code e ru (Num.const i) (V.const b)))
  · rintro (rfl|lt)
    · exact id
    · exact (lt0 i lt).elim
  · intro n ih h rn
    rcases h with rfl|lt
    · exact rn
    · exact ih (ltS.mp lt) ((inherits (steps n) b rn).1)

theorem initial_chain (e : Params M) {x : M.obj} {v : N M}
    (steps : Steps e x v) {i j : N M} (le : i ≤ j) :
    Initial (frontL (run e x v i)) (frontL (run e x v j)) ∧
      Initial (frontU (run e x v i)) (frontU (run e x v j)) ∧
      Initial (frontT (run e x v i)) (frontT (run e x v j)) := by
  apply IU823FO.D.ind (r:=fun j => i ≤ j → Initial (frontL (run e x v i)) (frontL (run e x v j)) ∧
    Initial (frontU (run e x v i)) (frontU (run e x v j)) ∧
    Initial (frontT (run e x v i)) (frontT (run e x v j))) _ _ _ j le
  · let n := Num.norm (V.root M)
    let r := FnV.fixed (A:=base M) (run_inside e x v)
    let a := r.call (Num.const i)
    let b := r.call n
    exact ((Num.const i).le n).imp
      ((initial_code a.lo b.lo).and ((initial_code a.hi.lo b.hi.lo).and (initial_code a.hi.hi.lo b.hi.hi.lo)))
  · rintro (rfl|lt)
    · exact ⟨initial_refl _,initial_refl _,initial_refl _⟩
    · exact (lt0 i lt).elim
  · intro n ih h
    rcases h with rfl|lt
    · exact ⟨initial_refl _,initial_refl _,initial_refl _⟩
    · obtain ⟨a,b,c⟩ := ih (ltS.mp lt)
      obtain ⟨p,q,r⟩ := initials (steps n)
      exact ⟨initial_trans a p,initial_trans b q,initial_trans c r⟩

def diagonalN (e : Params M) (x : M.obj) (v d : N M) :=
  naturalPayload (image e x (run e x v (S (S d)))) e.P.I e.P.L d

def diagonalBit (e : Params M) (x : M.obj) (v d : N M) :=
  bit (binaryPayload (image e x (run e x v (S (S d)))) e.P.I e.P.B) d

theorem diagonal_n_code (e : Params M) {x : Γ → M.obj} (dx : V A x) {v d : Γ → N M}
    (dv : Num A v) (dd : Num A d) : Num A (fun t => diagonalN e (x t) (v t) (d t)) :=
  (natural_payload_code (image_code e dx (run_code e dx dv dd.s.s)) (V.const e.P.I) (V.const e.P.L)).call dd

theorem diagonal_bit_code (e : Params M) {x : Γ → M.obj} (dx : V A x) {v d : Γ → N M}
    (dv : Num A v) (dd : Num A d) : Num A (fun t => diagonalBit e (x t) (v t) (d t)) :=
  (binary_payload_code (image_code e dx (run_code e dx dv dd.s.s)) (V.const e.P.I) (V.const e.P.B)).bit.call dd

theorem diagonal_n_inside (e : Params M) (x : M.obj) (v : N M) : Inside (diagonalN e x v) :=
  graph_exists (diagonal_n_code e (V.const x) (Num.const v) (Num.norm (V.root M)))

theorem diagonal_bit_inside (e : Params M) (x : M.obj) (v : N M) : Inside (diagonalBit e x v) :=
  graph_exists (diagonal_bit_code e (V.const x) (Num.const v) (Num.norm (V.root M)))

def limit (e : Params M) (x : M.obj) (v : N M) :=
  rebuild e.P.a e.P.I e.P.B e.P.L (graphOf (diagonalN e x v)) (tape (diagonalBit e x v))

theorem limit_in_X (e : Params M) (x : M.obj) (v : N M) : M.mem (limit e x v) e.P.X :=
  (e.P.raw _).mpr (rebuilt_maps _ _ _ _ _ _)

theorem limit_agrees (e : Params M) {x : M.obj} {v : N M}
    (st : ∀ n, Legal e x (run e x v n)) (steps : Steps e x v)
    (hL : HasPaths e.P → Unbounded e.P.L) (n : N M) :
    Agree e.P (HasPaths e.P) (image e x (run e x v (S n))) (limit e x v) n := by
  have earlier (j : N M) (jh : j < n) : S (S j) ≤ S n := by
    rcases casesN n with rfl|⟨i,rfl⟩
    · exact (lt0 j jh).elim
    · exact monoS (monoS (ltS.mp jh))
  have two (i : N M) (ih : i < n) :
      Agree e.P (HasPaths e.P) (image e x (run e x v (S (S i)))) (image e x (run e x v (S n))) (S i) := by
    have r := row_chain e steps (earlier i ih) _ (st (S n)).2
    exact (locks (steps (S i))).2 _ r
  constructor
  · intro hp j jh
    unfold limit
    rw [rebuilt_natural _ e.P.index e.P.one (hL hp) (fun a => (e.P.classes a).2),
      (diagonal_n_inside e x v).graph.fun_eq]
    exact ((two j jh).1 hp j (next j)).symm
  · intro j jh
    unfold limit
    rw [rebuilt_binary _ e.P.index e.P.one e.P.bi (fun a => (e.P.classes a).1),
      (diagonal_bit_inside e x v).bit_tape]
    have b : IU823FO.bool (diagonalBit e x v j) = diagonalBit e x v j :=
      bit_bool (binaryPayload (image e x (run e x v (S (S j)))) e.P.I e.P.B) j
    rw [b]
    exact ((two j jh).2 j (next j)).symm

theorem limit_in_row (e : Params M) {C K x : M.obj} (basis : Refined e.P C e.B)
    (raw : IU311Internal.Raw M e.p K) (za : M.mem e.z e.P.a) (ia : M.mem e.i e.P.a) (ja : M.mem e.j e.P.a)
    (zv : IU4102.void e.z) (si : IU4102.succ e.z e.i) (sj : IU4102.succ e.i e.j)
    {v : N M} (st : ∀ n, Legal e x (run e x v n)) (steps : Steps e x v)
    (hL : HasPaths e.P → Unbounded e.P.L) (i : N M) :
    IU4102.row e.B (signedRow (run e x v i)).v (limit e x v) := by
  obtain ⟨n,control⟩ := finite_control e.P basis (HasPaths e.P) (fun h => h) hL (signedRow (run e x v i))
  let j := cp i n
  apply (control (image e x (run e x v (S j))) (limit e x v)
    (image_raw e raw za ia ja zv si sj _) (limit_in_X e x v)
    (agree_mono e.P _ (cpR i n) (limit_agrees e st steps hL j))).mp
  exact row_chain e steps (ll (cpL i n) (le_of_lt (next j))) _ (st (S j)).2

theorem limit_in_core (e : Params M) {C K G c D Q x : M.obj}
    (basis : Refined e.P C e.B) (bank : RowBank e.P e.B e.z G c D e.O Q)
    (raw : IU311Internal.Raw M e.p K) (za : M.mem e.z e.P.a) (ia : M.mem e.i e.P.a) (ja : M.mem e.j e.P.a)
    (zv : IU4102.void e.z) (si : IU4102.succ e.z e.i) (sj : IU4102.succ e.i e.j)
    {v : N M} (st : ∀ n, Legal e x (run e x v n)) (steps : Steps e x v)
    (hL : HasPaths e.P → Unbounded e.P.L) : M.mem (limit e x v) D := by
  apply (bank.exact_core _ (limit_in_X e x v)).mpr
  intro i
  exact (inherits (steps i) _ (limit_in_row e basis raw za ia ja zv si sj st steps hL (S i))).2

end IU4101ThreeSortLimit
