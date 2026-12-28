import IU1772UniformDigits
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Uniform
open IUActualGroundForcing ZFSet Thin Spines Hulls
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S B Z₀ Q Γ Ξ Ω Δ : ZFSet.{u}}


def Envs (N O U A : ZFSet.{u}) :=
  A ∈ N ∧ ∀ v, v ∈ A ↔ v ∈ N ∧ IsFunc O U v

def Stores (v : ZFSet.{u}) (a : Nat → ZFSet.{u}) := ∀ i, pair (num i) (a i) ∈ v

theorem envs (W : Space N) (om : O ∈ N) (um : U ∈ N) : ∃ A, Envs N O U A := by
  obtain ⟨Y,m,r⟩ := W.power (W.prod om um)
  have v := two om um
  obtain ⟨A,h,k⟩ := select W m v (Test.func W (parameter v 0) (parameter v 1) input)
  exact ⟨A,h,fun a => (k a).trans ⟨fun ⟨y,f⟩ => ⟨((r _).mp y).1,f⟩,
    fun ⟨l,f⟩ => ⟨(r _).mpr ⟨l,f.1⟩,f⟩⟩⟩

theorem Envs.read (e : Envs N O U A) (o : Digits O) (k : v ∈ A) :
    ∃ a, Stores v a := by
  have f (i : Nat) : ∃ x, pair (num i) x ∈ v := (((e.2 _).mp k).2.2 _ (o.mem i)).exists
  choose a d using f
  exact ⟨a,d⟩

theorem Stores.in_U {a : Nat → ZFSet.{u}} (r : Stores v a) (fn : IsFunc O U v) : Params U a :=
  fun i => (pair_mem_prod.mp (fn.1 (r i))).2

theorem Stores.iff {a : Nat → ZFSet.{u}} (r : Stores v a) (fn : IsFunc O U v)
    (o : Digits O) (j : Nat) : pair (num j) x ∈ v ↔ x = a j :=
  ⟨fun u => (fn.2 _ (o.mem j)).unique u (r j),fun k => k.symm ▸ r j⟩

def Shift (O v x i y : ZFSet.{u}) :=
  (i = num 0 ∧ y = x) ∨ ∃ j ∈ O, Step j i ∧ pair j y ∈ v

def prepend (O U v x : ZFSet.{u}) := pairSep (Shift O v x) O U

theorem prepend_mem (W : Space N) (o : Digits O) (om : O ∈ N) (um : U ∈ N)
    (vm : v ∈ N) (xm : x ∈ N) : prepend O U v x ∈ N := by
  have p := ((two om vm).cons xm).cons (W.down om (o.mem 0))
  exact relation W om um p _
    (((Test.eq Slot.new.up (parameter p 0).up.up).and (Test.eq Slot.new (parameter p 1).up.up)).or
      (Test.someIn W (parameter p 2).up.up
        ((Test.Step W Slot.new Slot.new.up.up).and
          (Test.edge W Slot.new Slot.new.up (parameter p 3).up.up.up))))

theorem shift_step (o : Digits O) (j : Nat) :
    Shift O v x (num (j+1)) y ↔ pair (num j) y ∈ v := by
  refine ⟨?_,fun p => .inr ⟨_,o.mem j,num_step j,p⟩⟩
  rintro (⟨k,_⟩|⟨w,l,h,e⟩)
  · exact (Nat.succ_ne_zero j (digit_inj k)).elim
  obtain ⟨i,rfl⟩ := (o.2 _).mp l
  have q := digit_inj (show num.{u} (j+1) = num (i+1) from step_one h)
  exact Nat.succ.inj q.symm ▸ e

theorem prepend_spec (o : Digits O) (fn : IsFunc O U v)
    {a : Nat → ZFSet.{u}} (r : Stores v a) (xu : x ∈ U) :
    IsFunc O U (prepend O U v x) ∧ Stores (prepend O U v x) (push x a) := by
  have p (i : Nat) (y) : pair (num i) y ∈ prepend O U v x ↔ y = push x a i := by
    unfold prepend
    rw [rel_pair,and_iff_right (o.mem i)]
    cases i with
    | zero =>
      refine ⟨?_,fun e => ⟨e.symm ▸ xu,.inl ⟨rfl,e⟩⟩⟩
      rintro ⟨_,k⟩
      rcases k with w|⟨_,_,l,_⟩
      · exact w.2
      exact (notMem_empty _ l.1).elim
    | succ j =>
      rw [shift_step o,r.iff fn o]
      exact ⟨And.right,fun e => ⟨e.symm ▸ r.in_U fn j,e⟩⟩
  refine ⟨⟨rel_sub,?_⟩,fun i => (p i _).mpr rfl⟩
  intro z h
  obtain ⟨i,rfl⟩ := (o.2 _).mp h
  exact ⟨_,(p i _).mpr rfl,fun _ e => (p i _).mp e⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Uniform
end
