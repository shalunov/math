import SharpActualEMFiniteTheoryReplay
import SharpActualEMInitialOrders
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {X : Type} {r : X → X → Prop} {C T D : X → Prop} {s t u v : Nat → X}

/-- A replay given on the left produces the actual uniquely selected
values on the right. The same tuple works for all subsequent probes. -/
theorem sharp_actual_em_reselect_finite
    (h : SharpEMFiniteTheoryReplay r C D s u v t)
    (w : Nat → X)
    (base : ∀ p : Formula, sharpClassSat r C s p ↔ sharpClassSat r T w p) :
    ∃ z, SharpEMFiniteTheoryReplay r C T s w v z ∧
      ∀ p : Formula, sharpClassSat r C v p ↔ sharpClassSat r T z p := by
  induction h generalizing w with
  | done => exact ⟨w,.done _ _,base⟩
  | @step a b a' b' p x y xc _ sx _ ux _ _ ih =>
    obtain ⟨z,zt,sz,uz,lifted⟩ := sharp_actual_em_unique_type_transport
      r C T a w p x base xc sx ux
    obtain ⟨w',trace,all⟩ := ih _ lifted
    exact ⟨w',.step p x z xc zt sx sz ux uz trace,all⟩

/-- Keep a named parameter at the front, even as new registers are
pushed. Each selector is renamed to skip precisely the parameter slot. -/
theorem sharp_actual_em_replay_over_parameter
    (h : SharpEMFiniteTheoryReplay r C T s t u v)
    (ξ η : X)
    (base : ∀ p : Formula,
      sharpClassSat r C (push ξ s) p ↔ sharpClassSat r T (push η t) p) :
    ∀ p : Formula, sharpClassSat r C (push ξ u) p ↔ sharpClassSat r T (push η v) p := by
  induction h with
  | done => exact base
  | @step a b a' b' q x y xc yt sx sy ux uy _ ih =>
    let skip := push 0 (fun i => i + 2)
    let flip := push 1 (push 0 (fun i => i + 2))
    have sk (A : X → Prop) (d : Nat → X) (z j : X) :
        sharpClassSat r A (push z (push j d)) (sharpRename skip q) ↔
          sharpClassSat r A (push z d) q := by
      have e : push z (push j d) ∘ skip = push z d := by
        funext i
        cases i <;> rfl
      rw [sharp_actual_em_rename_sat,e]
    have read (A : X → Prop) (d : Nat → X) (z j : X) (p : Formula) :
        sharpClassSat r A (push z (push j d)) (sharpRename flip p) ↔
          sharpClassSat r A (push j (push z d)) p := by
      have e : push z (push j d) ∘ flip = push j (push z d) := by
        funext i
        rcases i with _|_|i <;> rfl
      rw [sharp_actual_em_rename_sat,e]
    have next := sharp_actual_em_unique_type_extend r C T (push ξ a) (push η b)
      (sharpRename skip q) x y base xc yt ((sk _ _ _ _).mpr sx) ((sk _ _ _ _).mpr sy)
      (fun z zc h => ux z zc ((sk _ _ _ _).mp h))
      (fun z zt h => uy z zt ((sk _ _ _ _).mp h))
    apply ih
    intro p
    exact (read C a x ξ p).symm.trans ((next _).trans (read T b y η p))

/-- Remarkability for every finite sequence of uniquely defined outputs.
Goodness is used only at the actual old value, below the first moved point. -/
theorem sharp_actual_em_remarkable_finite
    (h : SharpEMFiniteTheoryReplay r C T s t u v)
    (lower : X) (i : Nat) (below : r (u i) lower)
    (good : ∀ x, r x lower → ∀ p : Formula,
      sharpClassSat r C (push x s) p ↔ sharpClassSat r T (push x t) p) :
    u i = v i ∧ r (v i) lower := by
  have e : u i = v i := (sharp_actual_em_replay_over_parameter h _ _
    (good _ below) (.eq 0 (i+1))).mp rfl
  exact ⟨e,e ▸ below⟩

variable {V : ZFCModel.{0}} {G : SharpEMDecoder V}
  {U A O γ Z E D₀ I S R W H P Plus K F E' D' I' S' R' W' Y J : V.obj}

/-- Every lower parameter in the target has an actual preimage in the
source hull, below the corresponding source point. This transports the
entire tail comparison over the cut, including newly collapsed ordinals. -/
theorem sharp_actual_em_indiscernible_image
    (q : SharpEMRealized G U A O γ Z E D₀ I S R W H P Plus K F E' D' I' S' R' W' Y J)
    {a : V.obj} (ah : V.mem a H) {f g : Nat → V.obj}
    (fh : ∀ n, V.mem (f n) H) (gh : ∀ n, V.mem (g n) H)
    (good : ∀ x, V.mem x a → ∀ p : Formula,
      sharpClassSat V.mem (fun z => V.mem z U) (push x f) p ↔
      sharpClassSat V.mem (fun z => V.mem z U) (push x g) p) :
    ∀ x, V.mem x (V.app F a) → ∀ p : Formula,
      sharpClassSat V.mem (fun z => V.mem z K) (push x (V.app F ∘ f)) p ↔
      sharpClassSat V.mem (fun z => V.mem z K) (push x (V.app F ∘ g)) p := by
  intro x xa p
  obtain ⟨y,yh,rfl⟩ := q.onto _ (q.trans _ (q.map.2 _ ah).1 _ xa)
  have read (v : Nat → V.obj) (vh : ∀ n, V.mem (v n) H) :
      sharpClassSat V.mem (fun z => V.mem z U) (push y v) p ↔
      sharpClassSat V.mem (fun z => V.mem z K) (push (V.app F y) (V.app F ∘ v)) p := by
    have e : (fun n => V.app F ((push y v) n)) = push (V.app F y) (V.app F ∘ v) := by
      funext n
      cases n <;> rfl
    rw [← e]
    refine sharp_actual_em_realized_theory q _ ?_ p
    intro n
    cases n with
    | zero => exact yh
    | succ n => exact vh n
  exact (read f fh).symm.trans
    ((good y ((q.atomic y a yh ah).mp xa) p).trans (read g gh))

/-- The right-hand tuple of outputs is obtained by reselection inside the
actual collapse. The conclusion applies simultaneously to every output
slot that happens to be below the moved point. -/
theorem sharp_actual_em_remarkable_image
    (q : SharpEMRealized G U A O γ Z E D₀ I S R W H P Plus K F E' D' I' S' R' W' Y J)
    {a : V.obj} (ah : V.mem a H) {f g l m z : Nat → V.obj}
    (fh : ∀ n, V.mem (f n) H) (gh : ∀ n, V.mem (g n) H)
    (same : ∀ p : Formula, sharpClassSat V.mem (fun x => V.mem x U) f p ↔
      sharpClassSat V.mem (fun x => V.mem x U) g p)
    (good : ∀ x, V.mem x a → ∀ p : Formula,
      sharpClassSat V.mem (fun z => V.mem z U) (push x f) p ↔
      sharpClassSat V.mem (fun z => V.mem z U) (push x g) p)
    (source : SharpEMFiniteTheoryReplay V.mem (fun x => V.mem x U) (fun x => V.mem x U) f l m z) :
    let C' := fun x => V.mem x K
    ∃ u v, SharpEMFiniteTheoryReplay V.mem C' C' (V.app F ∘ f) (V.app F ∘ g) u v ∧
      (∀ p : Formula, sharpClassSat V.mem (fun x => V.mem x U) m p ↔
        sharpClassSat V.mem C' u p) ∧
      (∀ p : Formula, sharpClassSat V.mem C' u p ↔ sharpClassSat V.mem C' v p) ∧
      ∀ i, V.mem (u i) (V.app F a) → u i = v i := by
  let C' := fun x => V.mem x K
  obtain ⟨u,left,all⟩ := sharp_actual_em_reselect_finite (T := C') source (V.app F ∘ f)
    (sharp_actual_em_realized_theory q f fh)
  have base (p : Formula) : sharpClassSat V.mem C' (V.app F ∘ f) p ↔
      sharpClassSat V.mem C' (V.app F ∘ g) p :=
    (sharp_actual_em_realized_theory q f fh p).symm.trans
      ((same p).trans (sharp_actual_em_realized_theory q g gh p))
  have rev : ∀ {s t u v : Nat → V.obj},
      SharpEMFiniteTheoryReplay V.mem (fun x => V.mem x U) C' s t u v →
      SharpEMFiniteTheoryReplay V.mem C' (fun x => V.mem x U) t s v u := by
    intro s t u v h
    induction h with
    | done => exact .done _ _
    | step p x y xc yt sx sy ux uy _ ih => exact .step p y x yt xc sy sx uy ux ih
  obtain ⟨v,paired,all'⟩ := sharp_actual_em_reselect_finite (rev left) _ base
  exact ⟨u,v,paired,all,all',fun i low =>
    (sharp_actual_em_remarkable_finite paired _ i low
      (sharp_actual_em_indiscernible_image q ah fh gh good)).1⟩

end IU13B2.Dyadic.InternalTree.Loom
