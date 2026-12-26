import IU862NativeClopenMerge

/-! Canonical mass of an actual internally clopen set: the whole
binary reduction is invariant under changing the finite grid depth. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000

def TapeLocal (M : Model.{u}) (E : M.obj) (n : N M) :=
  ∀ x y : Real M, TapePrefix M n x y → (M.mem x.v E ↔ M.mem y.v E)

def FunctionLocal (M : Model.{u}) (f : M.obj) (n : N M) :=
  ∀ x y : Real M, TapePrefix M n x y → read M f x.v = read M f y.v

theorem tape_prefix_lower {m n : N M} {x y : Real M} (e : TapePrefix M n x y) (h : m ≤ n) :
    TapePrefix M m x y := fun i l => e i (tll l h)

theorem tapeLocal_mono {E : M.obj} {m n : N M} (u : TapeLocal M E m) (h : m ≤ n) :
    TapeLocal M E n := fun x y e => u x y (tape_prefix_lower e h)

theorem child_prefix_succ {n b : N M} {x y : Real M} (h : TapePrefix M n x y) :
    TapePrefix M (S n) (ChildTape M x n b) (ChildTape M y n b) := by
  intro i hi
  rw [child_tape_bit,child_tape_bit]
  rcases ltS.mp hi with rfl|l
  · rw [ite_eq_left rfl,ite_eq_left rfl]
  · rw [ite_eq_right (ne_of_lt l),ite_eq_right (ne_of_lt l),h _ l]

theorem merge_local {add f : M.obj} {n : N M} (h : FunctionLocal M f (S n)) :
    FunctionLocal M (MergeAt M add f n) n := by
  intro x y e
  rw [merge_read,merge_read,h _ _ (child_prefix_succ e),h _ _ (child_prefix_succ e)]

variable {Γ : Type u} {A : Ctx M Γ}

theorem dTapeLocal {E : Γ → M.obj} {n : Γ → N M} (dE : V A E) (dn : Num A n) :
    D A (fun t => TapeLocal M (E t) (n t)) := by
  apply IU821FO.allR
  apply IU821FO.allR
  let x := (RV.view (V.last A)).up
  let y := RV.view (V.last A.up)
  exact (dTapePrefix dn.up.up x y).imp ((x.v.mem dE.up.up).iff (y.v.mem dE.up.up))

theorem dFunctionLocal {f : Γ → M.obj} {n : Γ → N M} (df : V A f) (dn : Num A n) :
    D A (fun t => FunctionLocal M (f t) (n t)) := by
  apply IU821FO.allR
  apply IU821FO.allR
  let x := (RV.view (V.last A)).up
  let y := RV.view (V.last A.up)
  exact (dTapePrefix dn.up.up x y).imp ((df.up.up.rd x.v).eq (df.up.up.rd y.v))

theorem reduce_local {T zero add : M.obj} (op : AdditiveMass M T zero add) (n : N M) :
    ∀ f, M.mem f (MapSpace M (C M) T) → FunctionLocal M f n →
      FunctionLocal M (Reduce M T add f n) 0 := by
  apply D.ind (r:=fun n => ∀ f, M.mem f (MapSpace M (C M) T) → FunctionLocal M f n →
    FunctionLocal M (Reduce M T add f n) 0) _ _ _ n
  · apply D.all
    let f := V.last (base M)
    let k := (Num.norm (V.root M)).up
    exact (f.mem (V.const _)).imp ((dFunctionLocal f k).imp
      (dFunctionLocal (vReduce T add f k) (Num.const 0)))
  · intro f df l
    rw [reduce_zero op df]
    exact l
  · intro k ih f df l
    rw [reduce_succ op df]
    exact ih _ ((mapSpace_spec _ _ _).mpr (merge_maps op ((mapSpace_spec _ _ _).mp df) k))
      (merge_local l)

def MarkValue (M : Model.{u}) (zero g E : M.obj) (n : N M) (x : M.obj) :=
  if M.mem x E then read M g (M.ordered n.v x) else zero

def MarkedWeights (M : Model.{u}) (zero g E : M.obj) (n : N M) :=
  InternalGraph M (C M) (MarkValue M zero g E n)

theorem vMarkValue (zero g : M.obj) {E : Γ → M.obj} {n : Γ → N M} {x : Γ → M.obj}
    (dE : V A E) (dn : Num A n) (dx : V A x) : V A (fun t => MarkValue M zero g (E t) (n t) (x t)) :=
  V.ite (dx.mem dE) ((V.const g).rd (dn.v.ord dx)) (V.const zero)

theorem marked_graph (zero g E : M.obj) (n : N M) :
    GraphOn M (C M) (MarkedWeights M zero g E n) (MarkValue M zero g E n) :=
  internal_graph_spec (vMarkValue zero g (V.const E) (Num.const n) (V.root M))

theorem vMarked (zero g : M.obj) {E : Γ → M.obj} {n : Γ → N M}
    (dE : V A E) (dn : Num A n) : V A (fun t => MarkedWeights M zero g (E t) (n t)) := by
  apply V.spec (r:=fun t z => GraphOn M (C M) z (MarkValue M zero g (E t) (n t)))
  · unfold GraphOn
    apply D.all
    apply D.iff ((V.last _).mem (V.last A).up)
    apply D.ex
    let x := V.last A.up.up
    exact (x.mem (V.const _)).and ((V.last A.up).up.eq
      (x.ord (vMarkValue zero g dE.up.up.up dn.up.up.up x)))
  · exact fun t z => ⟨fun h => M.ext _ _ fun a => (h a).trans (marked_graph _ _ _ _ a).symm,
      by rintro rfl; exact marked_graph _ _ _ _⟩

theorem marked_read (zero g E : M.obj) (n : N M) (x : Real M) :
    read M (MarkedWeights M zero g E n) x.v = MarkValue M zero g E n x.v :=
  at_read (marked_graph zero g E n) ((C_spec _).mpr ⟨_,rfl⟩)

theorem marked_maps {T zero one add g E : M.obj} (op : AdditiveMass M T zero add)
    (p : ProjectiveCylinders M T one add g) (n : N M) :
    Maps M (C M) T (MarkedWeights M zero g E n) := by
  apply maps_of_graph (marked_graph _ _ _ _)
  intro x hx
  unfold MarkValue
  split
  · exact p.1.2 _ (pair_mem n.ok hx)
  · exact op.zero_mem

theorem marked_local {T zero one add g E : M.obj} {n : N M}
    (p : ProjectiveCylinders M T one add g) (d : TapeLocal M E n) :
    FunctionLocal M (MarkedWeights M zero g E n) n := by
  intro x y e
  simp only [marked_read,MarkValue]
  by_cases h : M.mem x.v E
  · rw [ite_eq_left h,ite_eq_left ((d x y e).mp h),p.2.2.1 _ _ _ e]
  · rw [ite_eq_right h,ite_eq_right (fun he => h ((d x y e).mpr he))]

theorem marked_refine {T zero one add g E : M.obj} {n : N M}
    (op : AdditiveMass M T zero add) (p : ProjectiveCylinders M T one add g)
    (d : TapeLocal M E n) :
    MergeAt M add (MarkedWeights M zero g E (S n)) n = MarkedWeights M zero g E n := by
  apply maps_eq_at (merge_maps op (marked_maps (E:=E) op p (S n)) n) (marked_maps op p n)
  intro x hx
  obtain ⟨r,rfl⟩ := (C_spec _).mp hx
  simp only [merge_read,marked_read,MarkValue]
  have both (b : N M) := d r (ChildTape M r n b) (child_tape_prefix r n b)
  by_cases h : M.mem r.v E
  · rw [ite_eq_left h,ite_eq_left ((both 0).mp h),ite_eq_left ((both 1).mp h),← p.2.2.2 n r]
  · rw [ite_eq_right h,ite_eq_right (fun hx => h ((both 0).mpr hx)),
        ite_eq_right (fun hx => h ((both 1).mpr hx)),op.zero_add op.zero_mem]

def ClopenValueAt (M : Model.{u}) (T zero add g E : M.obj) (n : N M) :=
  read M (Reduce M T add (MarkedWeights M zero g E n) n) (blank M).v

theorem vClopenValueAt (T zero add g : M.obj) {E : Γ → M.obj} {n : Γ → N M}
    (dE : V A E) (dn : Num A n) :
    V A (fun t => ClopenValueAt M T zero add g (E t) (n t)) :=
  (vReduce T add (vMarked zero g dE dn) dn).rd (V.const _)

theorem clopen_value_mem {T zero one add g E : M.obj}
    (op : AdditiveMass M T zero add) (p : ProjectiveCylinders M T one add g) (n : N M) :
    M.mem (ClopenValueAt M T zero add g E n) T := by
  have h := reduce_mem op ((mapSpace_spec _ _ _).mpr (marked_maps (E:=E) op p n)) n
  exact ((mapSpace_spec _ _ _).mp h).2 _ ((C_spec _).mpr ⟨_,rfl⟩)

theorem clopen_value_independent_of_point {T zero one add g E : M.obj} {n : N M}
    (op : AdditiveMass M T zero add) (p : ProjectiveCylinders M T one add g)
    (d : TapeLocal M E n) (x : Real M) :
    read M (Reduce M T add (MarkedWeights M zero g E n) n) x.v =
      ClopenValueAt M T zero add g E n :=
  reduce_local op n _ ((mapSpace_spec _ _ _).mpr (marked_maps op p n)) (marked_local p d)
    x (blank M) (fun i h => (lt0 i h).elim)

theorem clopen_value_refine {T zero one add g E : M.obj} {n : N M}
    (op : AdditiveMass M T zero add) (p : ProjectiveCylinders M T one add g) (d : TapeLocal M E n) :
    ClopenValueAt M T zero add g E (S n) = ClopenValueAt M T zero add g E n := by
  unfold ClopenValueAt
  rw [reduce_succ op ((mapSpace_spec _ _ _).mpr (marked_maps op p (S n))),
    marked_refine op p d]

theorem clopen_value_widen {T zero one add g E : M.obj} {m n : N M}
    (op : AdditiveMass M T zero add) (p : ProjectiveCylinders M T one add g)
    (d : TapeLocal M E m) (h : m ≤ n) :
    ClopenValueAt M T zero add g E n = ClopenValueAt M T zero add g E m := by
  apply D.ind (r:=fun n => m ≤ n →
    ClopenValueAt M T zero add g E n = ClopenValueAt M T zero add g E m) _ _ _ n h
  · let q := Num.norm (V.root M)
    exact ((Num.const m).le q).imp ((vClopenValueAt T zero add g (V.const E) q).eq (V.const _))
  · intro h
    rw [anti h (zle _)]
  · intro k ih l
    rcases l with eq|lt
    · rw [eq]
    · have e := ltS.mp lt
      exact (clopen_value_refine op p (tapeLocal_mono d e)).trans (ih e)

theorem clopen_value_depth_invariant {T zero one add g E : M.obj} {m n : N M}
    (op : AdditiveMass M T zero add) (p : ProjectiveCylinders M T one add g)
    (dm : TapeLocal M E m) (dn : TapeLocal M E n) :
    ClopenValueAt M T zero add g E m = ClopenValueAt M T zero add g E n := by
  rcases total m n with h|h
  · exact (clopen_value_widen op p dm h).symm
  · exact clopen_value_widen op p dn (.inr h)

def InternallyClopen (M : Model.{u}) (E : M.obj) :=
  M.sub E (C M) ∧ ∃ n : N M, TapeLocal M E n

def ClopenMass (M : Model.{u}) (T zero add g E : M.obj) :=
  pick M.empty (fun c => ∃ n : N M, TapeLocal M E n ∧
    c = ClopenValueAt M T zero add g E n)

theorem vClopenMass (T zero add g : M.obj) {E : Γ → M.obj} (dE : V A E) :
    V A (fun t => ClopenMass M T zero add g (E t)) := by
  apply V.pick (r:=fun t c => ∃ n : N M, TapeLocal M (E t) n ∧
    c = ClopenValueAt M T zero add g (E t) n) (V.const _)
  apply D.exN
  let n := Num.norm (V.last A.up)
  exact (dTapeLocal dE.up.up n).and
    ((V.last A).up.eq (vClopenValueAt T zero add g dE.up.up n))

theorem mass_of_depth {T zero one add g E : M.obj} {n : N M}
    (op : AdditiveMass M T zero add) (p : ProjectiveCylinders M T one add g) (d : TapeLocal M E n) :
    ClopenMass M T zero add g E = ClopenValueAt M T zero add g E n := by
  apply pick_spec ⟨n,d,rfl⟩
  rintro x ⟨m,h,rfl⟩
  exact clopen_value_depth_invariant op p h d

theorem dClopen {E : Γ → M.obj} (dE : V A E) : D A (fun t => InternallyClopen M (E t)) := by
  apply D.and (dSub dE (V.const _))
  apply D.exN
  exact dTapeLocal dE.up (Num.norm (V.last A))

def ClopenSpace (M : Model.{u}) := collect M (InternallyClopen M)

theorem clopenSpace_spec (E : M.obj) : M.mem E (ClopenSpace M) ↔ InternallyClopen M E := by
  apply collect_spec
  obtain ⟨B,h⟩ := sep (M.power (C M)) (dClopen (V.root M))
  exact ⟨B,fun E => (h E).trans ⟨And.right, fun q => ⟨(M.power_spec _ _).mpr q.1,q⟩⟩⟩

def ClopenLaw (M : Model.{u}) (T zero add g : M.obj) :=
  InternalGraph M (ClopenSpace M) (ClopenMass M T zero add g)

theorem clopenLaw_graph (T zero add g : M.obj) :
    GraphOn M (ClopenSpace M) (ClopenLaw M T zero add g) (ClopenMass M T zero add g) :=
  internal_graph_spec (vClopenMass T zero add g (V.root M))

theorem clopenLaw_maps {T zero one add g : M.obj}
    (op : AdditiveMass M T zero add) (p : ProjectiveCylinders M T one add g) :
    Maps M (ClopenSpace M) T (ClopenLaw M T zero add g) := by
  apply maps_of_graph (clopenLaw_graph _ _ _ _)
  intro E e
  obtain ⟨n,d⟩ := ((clopenSpace_spec E).mp e).2
  rw [mass_of_depth op p d]
  exact clopen_value_mem op p n

end IU862.Native.Iteration.Raw
end
