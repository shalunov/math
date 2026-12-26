import IU862NativeClopenPremeasure

/-! The canonical clopen content actually extends the original projective
cylinder masses, not just some additive normalized law. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4400000
set_option maxRecDepth 5700

def PulseValue (M : Model.{u}) (zero a : M.obj) (n : N M) (x : Real M) (y : M.obj) :=
  if TapePrefix M n x (view M y) then a else zero

def Pulse (M : Model.{u}) (zero a : M.obj) (n : N M) (x : Real M) :=
  InternalGraph M (C M) (PulseValue M zero a n x)

variable {Γ : Type u} {A : Ctx M Γ}

theorem vPulseValue (zero a : M.obj) {n : Γ → N M} {x : Γ → Real M} {y : Γ → M.obj}
    (dn : Num A n) (dx : RV A x) (dy : V A y) :
    V A (fun t => PulseValue M zero a (n t) (x t) (y t)) :=
  V.ite (dTapePrefix dn dx (RV.view dy)) (V.const a) (V.const zero)

theorem pulse_graph (zero a : M.obj) (n : N M) (x : Real M) :
    GraphOn M (C M) (Pulse M zero a n x) (PulseValue M zero a n x) :=
  internal_graph_spec (vPulseValue zero a (Num.const n) (RV.const x) (V.root M))

theorem pulse_read (zero a : M.obj) (n : N M) (x y : Real M) :
    read M (Pulse M zero a n x) y.v = if TapePrefix M n x y then a else zero := by
  rw [at_read (pulse_graph zero a n x) ((C_spec _).mpr ⟨_,rfl⟩),PulseValue,view_eq]

theorem vPulse (zero a : M.obj) {n : Γ → N M} {x : Γ → Real M}
    (dn : Num A n) (dx : RV A x) : V A (fun t => Pulse M zero a (n t) (x t)) := by
  apply V.spec (r:=fun t G => GraphOn M (C M) G (PulseValue M zero a (n t) (x t)))
  · unfold GraphOn
    apply D.all
    apply D.iff ((V.last _).mem (V.last A).up)
    apply D.ex
    let y := V.last A.up.up
    exact (y.mem (V.const _)).and ((V.last A.up).up.eq
      (y.ord (vPulseValue zero a dn.up.up.up dx.up.up.up y)))
  · exact fun t G => ⟨fun h => M.ext _ _ fun z => (h z).trans (pulse_graph _ _ _ _ z).symm,
      by rintro rfl; exact pulse_graph _ _ _ _⟩

theorem pulse_maps {T zero add a : M.obj} (op : AdditiveMass M T zero add)
    (ha : M.mem a T) (n : N M) (x : Real M) : Maps M (C M) T (Pulse M zero a n x) :=
  maps_of_graph (pulse_graph _ _ _ _) (by intro y _; unfold PulseValue; split; exact ha; exact op.zero_mem)

theorem tape_prefix_to_child (n b : N M) (x y : Real M) :
    TapePrefix M (S n) x (ChildTape M y n b) ↔ TapePrefix M n x y ∧ bit x n = bool b := by
  constructor
  · intro h
    exact ⟨fun i e => (h i (ltS.mpr (.inr e))).trans ((child_tape_prefix y n b i e).symm),
      (h n (next _)).trans (by rw [child_tape_bit,ite_eq_left rfl])⟩
  · rintro ⟨h,z⟩ i hi
    rcases ltS.mp hi with rfl|lt
    · rw [child_tape_bit,ite_eq_left rfl,z]
    · exact (h i lt).trans (child_tape_prefix y n b i lt)

theorem merge_pulse {T zero add a : M.obj} (op : AdditiveMass M T zero add)
    (ha : M.mem a T) (n : N M) (x : Real M) :
    MergeAt M add (Pulse M zero a (S n) x) n = Pulse M zero a n x := by
  apply maps_eq_at (merge_maps op (pulse_maps op ha (S n) x) n) (pulse_maps op ha n x)
  intro y hy
  obtain ⟨s,rfl⟩ := (C_spec _).mp hy
  simp only [merge_read,pulse_read,tape_prefix_to_child]
  by_cases h : TapePrefix M n x s
  · simp only [h,true_and,ite_true,IU823FO.bool,ite_eq_right (@nz M)]
    rcases two_bits x n with q|q
    · rw [ite_eq_left q,ite_eq_right (fun e => nz (e.symm.trans q)),op.add_zero ha]
    · rw [ite_eq_right (fun e => nz (q.symm.trans e)),ite_eq_left q,op.zero_add ha]
  · simp [h,op.zero_add op.zero_mem]

theorem reduce_pulse {T zero add a : M.obj} (op : AdditiveMass M T zero add)
    (ha : M.mem a T) (n : N M) (x : Real M) :
    Reduce M T add (Pulse M zero a n x) n = Pulse M zero a 0 x := by
  apply D.ind (r:=fun n => Reduce M T add (Pulse M zero a n x) n = Pulse M zero a 0 x) _ _ _ n
  · let m := Num.norm (V.root M)
    exact (vReduce T add (vPulse zero a m (RV.const x)) m).eq (V.const _)
  · exact reduce_zero op ((mapSpace_spec _ _ _).mpr (pulse_maps op ha 0 x))
  · intro j ih
    rw [reduce_succ op ((mapSpace_spec _ _ _).mpr (pulse_maps op ha (S j) x)),merge_pulse op ha,ih]

theorem tapeCylinder_clopen (n : N M) (x : Real M) :
    InternallyClopen M (TapeCylinder M n x) := by
  refine ⟨fun y h => ((tapeCylinder_spec _ _ _).mp h).1,n,?_⟩
  intro a b ab
  simp only [tapeCylinder_spec,view_eq,and_iff_right ((C_spec _).mpr ⟨a,rfl⟩),
    and_iff_right ((C_spec _).mpr ⟨b,rfl⟩)]
  exact ⟨fun h i l => (h i l).trans (ab i l),fun h i l => (h i l).trans (ab i l).symm⟩

theorem marked_cylinder {T zero one add g : M.obj} (op : AdditiveMass M T zero add)
    (p : ProjectiveCylinders M T one add g) (n : N M) (x : Real M) :
    MarkedWeights M zero g (TapeCylinder M n x) n =
      Pulse M zero (read M g (M.ordered n.v x.v)) n x := by
  have a := p.1.2 _ (pair_mem n.ok ((C_spec _).mpr ⟨x,rfl⟩))
  apply maps_eq_at (marked_maps op p n) (pulse_maps op a n x)
  intro y cy
  obtain ⟨r,rfl⟩ := (C_spec _).mp cy
  simp only [marked_read,pulse_read,MarkValue,tapeCylinder_spec,view_eq,and_iff_right cy]
  by_cases h : TapePrefix M n x r
  · rw [ite_eq_left h,ite_eq_left h,p.2.2.1 n x r h]
  · rw [ite_eq_right h,ite_eq_right h]

theorem clopen_mass_cylinder {T zero one add g : M.obj} (op : AdditiveMass M T zero add)
    (p : ProjectiveCylinders M T one add g) (n : N M) (x : Real M) :
    ClopenMass M T zero add g (TapeCylinder M n x) = read M g (M.ordered n.v x.v) := by
  have dn : TapeLocal M (TapeCylinder M n x) n := by
    intro a b ab
    simp only [tapeCylinder_spec,view_eq,and_iff_right ((C_spec _).mpr ⟨a,rfl⟩),
      and_iff_right ((C_spec _).mpr ⟨b,rfl⟩)]
    exact ⟨fun h i l => (h i l).trans (ab i l),fun h i l => (h i l).trans (ab i l).symm⟩
  have a := p.1.2 _ (pair_mem n.ok ((C_spec _).mpr ⟨x,rfl⟩))
  rw [mass_of_depth op p dn,ClopenValueAt,marked_cylinder op p,reduce_pulse op a,pulse_read,
    ite_eq_left (show TapePrefix M 0 x (blank M) from fun i hi => (lt0 i hi).elim)]

end IU862.Native.Iteration.Raw
end
