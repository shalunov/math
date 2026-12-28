import IU4101GroundOutput
import IU4101SyncCommon
set_option autoImplicit false
set_option relaxedAutoImplicit false
open IU16410 IU823FO IU4101Fusion IU4101RawPayload IU4101ADRecoding IU4101ChartLift
open IU4101Dictionary IU4101DictionaryInitial IU4101ProductRows IU4101Cantor
open IU4101ClosedShapeCode IU4102.Native
open InvariantsUniversality.Chapter6.InternalJ
noncomputable section
namespace IU4101CodedForce.Ground
attribute [local instance] IU4101Fusion.instMem
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 6500

/-- An actual row code u at address x reads exactly the positive outputs
seen by the filter D, coordinate by coordinate. -/
def Aligned (C F T D i : M.obj) (x : N M) (u : M.obj) : Prop :=
  IU4102.row C i u ∧ ∀ b : N M, bit (chartReal F i u) b = 1 ↔
    ∃ p, M.mem p D ∧ IU4102.rel T x.v b.v p

theorem aligned_code (C F T D₀ : M.obj) {i u : Γ → M.obj} {x : Γ → N M}
    (di : V A i) (dx : Num A x) (du : V A u) :
    D A (fun t => Aligned C F T D₀ (i t) (x t) (u t)) := by
  apply D.and
  · apply D.ex
    exact (val_code' (V.const C) di.up (V.last A)).and (du.up.mem (V.last A))
  apply D.allN
  let b := Num.norm (V.last A)
  apply D.iff
  · exact ((RV.view (((V.const F).rd di.up).rd du.up)).bit.call b).eq (Num.const 1)
  · apply D.ex
    exact ((V.last A.up).mem (V.const D₀)).and
      (rel_code' (V.const T) dx.up.up.v b.up.v (V.last A.up))

theorem hit_code (X Y D₀ D₁ : M.obj) {i x y : Γ → M.obj}
    (di : V A i) (dx : V A x) (dy : V A y) :
    D A (fun t => HitCommon X Y D₀ D₁ (i t) (x t) (y t)) := by
  apply D.ex
  apply D.ex
  let p := (V.last A).up
  let q := V.last A.up
  apply D.and (p.mem (V.const D₀))
  apply D.and (q.mem (V.const D₁))
  apply D.ex
  apply D.ex
  apply D.ex
  let Z := (V.last A.up.up).up.up
  let W := (V.last A.up.up.up).up
  let d := V.last A.up.up.up.up
  exact (val_code' (V.const X) di.up.up.up.up.up Z).and
    ((val_code' (V.const Y) di.up.up.up.up.up W).and
      ((rel_code' Z dx.up.up.up.up.up d p.up.up.up).and
        (rel_code' W dy.up.up.up.up.up d q.up.up.up)))

variable {a L C E Q F T U D₀ D₁ i j u v X Y : M.obj} {x y : N M}

/-- At each nonzero stage, the Cantor product uses the very same
numerical pairing as the address extension. -/
theorem chart_column (oa : IU4102.ord a) (tw : IU4102.tower M.omega a L C E Q)
    (rf : RowRecursion a L C F) (ia : M.mem i a) (nz : ¬ IU4102.void i)
    (ui : IU4102.row C i u) (n : N M) (ji : M.mem (childRank L i n) i) :
    column (chartReal F i u) n = chartReal F (childRank L i n) (read M u n.v) := by
  obtain ⟨R,pr,e⟩ := rf.step i ia
  obtain ⟨g,ev⟩ := built_graph (read M C i) (P := fun _ => True)
    (encoded_product_code (V.const (childMaps L i R)) (V.root M)).v (fun _ _ => trivial)
  have h : read M (read M F i) u = (encodedProduct (childMaps L i R) u).v := by
    rw [e]
    unfold stage
    simp only [nz,ite_false]
    exact read_old g ((ev _ _).mpr ⟨(row_read tw (.inl ia) u).mpr ui,rfl⟩)
  unfold chartReal
  rw [h,view_eq,column_encode]
  unfold encodedSlot
  rw [childMaps_read,past_read rf.fam pr ji (oa.1 i ia _ ji)]

def Moves (T : M.obj) : Prop :=
  ∀ (x n b : N M) (p : M.obj), IU4102.rel T x.v (cp n b).v p ↔
    IU4102.rel T (descend x n).v b.v p

theorem observations_move (H : IU4102.ZF M.obj) (P O R : M.obj) :
    Moves (observations P O R) := by
  intro x n b p
  rw [observations_spec H,observations_spec H]
  simp only [x.ok,(cp n b).ok,(descend x n).ok,b.ok,true_and,asN_v,
    Observation,Mark,locate_descend]

theorem Aligned.child (H : IU4102.ZF M.obj) (oa : IU4102.ord a)
    (tw : IU4102.tower M.omega a L C E Q) (lad : IU4102.ladder M.omega a L)
    (slots : ∀ i, M.mem i a → IU4102.lim i → ∀ k, LadderDomain L i k ↔ M.mem k M.omega)
    (rf : RowRecursion a L C F) (ia : M.mem i a) (nz : ¬ IU4102.void i)
    (move : Moves T) (h : Aligned C F T D₀ i x u) (n : N M) (ji : M.mem j i)
    (e : childRank L i n = j) :
    Aligned C F T D₀ j (descend x n) (read M u n.v) := by
  subst j
  have row := (nonzero_row H tw lad (.inl ia) nz (slots i ia) u).mp h.1
  refine ⟨row.2 n _ (legal_read_old row.1 n.ok),fun b => ?_⟩
  rw [← chart_column oa tw rf ia nz h.1 n ji,column_bit]
  -- The trace at an address descends by transporting the coordinate.
  exact (h.2 (cp n b)).trans (exists_congr fun p => and_congr_right fun _ => move x n b p)

theorem chart_injective (rf : RowRecursion a L C F) (ia : M.mem i a)
    (ui : IU4102.row C i u) (vi : IU4102.row C i v) (e : chartReal F i u = chartReal F i v) :
    u = v := by
  have bij := rf.chart i ia
  have hu := legal_read_old bij.graph ui
  have hv := legal_read_old bij.graph vi
  have repr (z : M.obj) (hz : IU4102.row C i z) :
      (chartReal F i z).v = read M (read M F i) z := by
    let r : Real M := ⟨_,(M.power_spec _ _).mp (IU4103.typed bij.graph (legal_read_old bij.graph hz)).2⟩
    exact congrArg Real.v (view_eq r)
  apply bij.inj u v _ hu
  rw [← repr u ui,e,repr v vi]
  exact hv


def Agreement (C E F T U X Y D₀ D₁ i : M.obj) : Prop :=
  ∀ (x y : N M) (u v : M.obj), Aligned C F T D₀ i x u → Aligned C F U D₁ i y v →
    (IU4102.rel E i u v ↔ HitCommon X Y D₀ D₁ i x.v y.v)

theorem agreement_code (C E F T U X Y D₀ D₁ : M.obj) {i : Γ → M.obj}
    (di : V A i) : D A (fun t => Agreement C E F T U X Y D₀ D₁ (i t)) := by
  apply D.allN
  apply D.allN
  apply D.all
  apply D.all
  let j := di.up.up.up.up
  let x := Num.norm (V.last A).up.up.up
  let y := Num.norm (V.last A.up).up.up
  let u := (V.last A.up.up).up
  let v := V.last A.up.up.up
  exact (aligned_code C F T D₀ j x u).imp ((aligned_code C F U D₁ j y v).imp
    ((rel_code' (V.const E) j u v).iff (hit_code X Y D₀ D₁ j x.v y.v)))

theorem aligned_zero (rf : RowRecursion a L C F) (ia : M.mem i a)
    (left : Aligned C F T D₀ i x u) (right : Aligned C F U D₁ i y v) :
    u = v ↔ ∀ b, M.mem b M.omega →
      ((∃ p, M.mem p D₀ ∧ IU4102.rel T x.v b p) ↔ ∃ q, M.mem q D₁ ∧ IU4102.rel U y.v b q) := by
  constructor
  · rintro rfl b bw
    exact (left.2 ⟨b,bw⟩).symm.trans (right.2 ⟨b,bw⟩)
  · intro e
    apply chart_injective rf ia left.1 right.1
    apply Real.by_bit
    intro b
    have ok := (left.2 b).trans ((e b.v b.ok).trans (right.2 b).symm)
    unfold bit at ok ⊢
    split <;> split <;> simp_all only [ite_true,ite_false,Ne.symm IU823FO.nz,
      iff_false,iff_true,not_true_eq_false]

theorem aligned_hit {S : M.obj → M.obj → Prop}
    (gu : IU4102.fam u (IU4102.el M.omega)) (gv : IU4102.fam v (IU4102.el M.omega))
    (check : ∀ n m : N M, IU4102.rel E j (read M u n.v) (read M v m.v) ↔
      S (descend x n).v (descend y m).v) :
    IU4102.hit E j u v ↔ ∀ n u', IU4102.rel (addresses M) x.v n u' →
      ∃ m v', IU4102.rel (addresses M) y.v m v' ∧ S u' v' := by
  have child := (addresses_spec M).2
  have g := (addresses_spec M).1
  constructor
  · intro h n u' nu
    obtain ⟨k,xk,ku⟩ := nu
    let n' : N M := ⟨n,(IU4103.typed (g.2 _ _ xk).1 ku).1⟩
    have e := (child x n' u').mp ⟨k,xk,ku⟩
    rw [e]
    obtain ⟨m,v',mv,r⟩ := h n _ (legal_read_old gu n'.ok)
    let m' : N M := ⟨m,(IU4103.typed gv mv).1⟩
    refine ⟨m,_,(child y m' _).mpr rfl,(check n' m').mp ?_⟩
    exact (show read M v m'.v = v' from read_old gv mv).symm ▸ r
  · intro h n u' nu
    let n' : N M := ⟨n,(IU4103.typed gu nu).1⟩
    obtain ⟨m,v',mv,r⟩ := h n _ ((child x n' _).mpr rfl)
    obtain ⟨k,yk,kv⟩ := mv
    let m' : N M := ⟨m,(IU4103.typed (g.2 _ _ yk).1 kv).1⟩
    have e := (child y m' v').mp ⟨k,yk,kv⟩
    rw [e] at r
    exact ⟨m,_,legal_read_old gv m'.ok,
      (show read M u n'.v = u' from read_old gu nu) ▸ (check n' m').mpr r⟩

end IU4101CodedForce.Ground

