import IU1772UniformOperations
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


def Correct (O U A F d S : ZFSet.{u}) :=
  ∀ i ∈ d, ∀ v ∈ A, pair i v ∈ S ↔ Eval O U A F S i v

def correctTest {α : Type (u+1)} {ctx : Env N α} {a b f g d s : α → ZFSet.{u}}
    (W : Space N) (r : labels ctx) (ho : Slot ctx a) (hu : Slot ctx b)
    (ha : Slot ctx f) (hf : Slot ctx g) (hd : Slot ctx d) (hs : Slot ctx s) :
    Test ctx (fun w => Correct (a w) (b w) (f w) (g w) (d w) (s w)) :=
  Test.every W hd (Test.every W ha.up
    ((Test.edge W Slot.new.up Slot.new hs.up.up).iff
      (evalTest W r.up.up ho.up.up hu.up.up ha.up.up hf.up.up hs.up.up Slot.new.up Slot.new)))

theorem eval_mem (W : Space N) (om : O ∈ N) (um : U ∈ N) (am : A ∈ N)
    (fm : F ∈ N) (sm : S ∈ N) (im : i ∈ N) (o : Digits O) :
    ZFSet.sep (Eval O U A F S i) A ∈ N := by
  have p : Params N num := fun j => W.down om (o.mem j)
  have v := (((((p.cons om).cons um).cons am).cons fm).cons sm).cons im
  have r : labels (root N (push i (push S (push F (push A (push U (push O num))))))) :=
    fun j => parameter v (j+6)
  exact sep_mem W am v _ (evalTest W r (parameter v 5) (parameter v 4)
    (parameter v 3) (parameter v 2) (parameter v 1) (parameter v 0) input)

theorem digit_eq {i j : Nat} : num.{u} i = num j ↔ i = j := ⟨digit_inj,congrArg num⟩

theorem eval_move (h : ∀ j ∈ i, ∀ a ∈ A, pair j a ∈ S ↔ pair j a ∈ R) (ov : v ∈ A)
    (e : Eval O U A F S i v) : Eval O U A F R i v := by
  obtain ⟨l,lo,x,xo,y,yo,b,k,ef⟩ := e
  refine ⟨l,lo,x,xo,y,yo,b,k,?_⟩
  rcases ef with ⟨rfl,q⟩|⟨rfl,q⟩|⟨rfl,q,p⟩|⟨rfl,q⟩|⟨rfl,z,zu,w,wa,u,p⟩
  · exact .inl ⟨rfl,q⟩
  · exact .inr (.inl ⟨rfl,q⟩)
  · simp [Good,digit_eq] at k
    exact .inr (.inr (.inl ⟨rfl,(h _ k.1 _ ov).mp q,(h _ k.2 _ ov).mp p⟩))
  · simp [Good,digit_eq] at k
    exact .inr (.inr (.inr (.inl ⟨rfl,fun r => q ((h _ k _ ov).mpr r)⟩)))
  · simp [Good,digit_eq] at k
    exact .inr (.inr (.inr (.inr ⟨rfl,z,zu,w,wa,u,(h _ k _ wa).mp p⟩)))

theorem eval_local (h : ∀ j ∈ i, ∀ a ∈ A, pair j a ∈ S ↔ pair j a ∈ R) (ov : v ∈ A) :
    Eval O U A F S i v ↔ Eval O U A F R i v :=
  ⟨eval_move h ov,eval_move (fun _ l _ k => (h _ l _ k).symm) ov⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Uniform
end
