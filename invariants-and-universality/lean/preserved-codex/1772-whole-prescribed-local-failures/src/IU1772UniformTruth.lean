import IU1772UniformMeaning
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


def Accept (N O U A c v : ZFSet.{u}) :=
  split N c fun i F => ∃ d ∈ O, Step i d ∧ ∃ S ∈ N, Correct O U A F d S ∧ pair i v ∈ S

def truth (N O U A C : ZFSet.{u}) := pairSep (Accept N O U A) C A

theorem truth_mem (W : Space N) (o : Digits O) (om : O ∈ N) (um : U ∈ N)
    (e : Envs N O U A) (b : Scripts N O C) : truth N O U A C ∈ N := by
  have p : Params N num := fun i => W.down om (o.mem i)
  have v := ((p.cons om).cons um).cons e.1
  have r : labels (root N (push A (push U (push O num)))) := fun i => parameter v (i+3)
  exact relation W b.1 e.1 v _ (splitTest W Slot.new.up
    (fun w i F => ∃ d ∈ O, Step i d ∧ ∃ S ∈ N, Correct O U A F d S ∧ pair i w.1 ∈ S)
    (Test.someIn W (parameter v 2).up.up.up.up
      ((Test.Step W Slot.new.up.up Slot.new).and
        ((correctTest W r.up.up.up.up.up.up (parameter v 2).up.up.up.up.up.up
          (parameter v 1).up.up.up.up.up.up (parameter v 0).up.up.up.up.up.up
          Slot.new.up.up Slot.new.up Slot.new).and
         (Test.edge W Slot.new.up.up.up Slot.new.up.up.up.up Slot.new)).ex)))

theorem truth_read (W : Space N) (o : Digits O) (om : O ∈ N) (um : U ∈ N)
    (e : Envs N O U A) (b : Scripts N O C) (cc : c ∈ C) (va : v ∈ A)
    {φ : Sentence} (h : Encodes c φ) {a : Nat → ZFSet.{u}} (r : Stores v a) :
    pair c v ∈ truth N O U A C ↔ Holds U a φ := by
  obtain ⟨i,F,rfl,q⟩ := h
  obtain ⟨io,fm,d,do',s,p⟩ := (b.2 _ _).mp cc
  unfold truth Accept
  rw [rel_pair,split_iff]
  constructor
  · rintro ⟨_,_,_,_,j,_,k,S,_,u,l⟩
    have eq := (step_one k).trans (step_one s).symm
    subst j
    exact (parsed_truth W o om um e do' p u s.1 q va r).mp l
  intro t
  obtain ⟨S,sm,_,u⟩ := correct_exists W o om um e.1 fm do'
  exact ⟨cc,va,W.down om io,fm,d,do',s,S,sm,u,
    (parsed_truth W o om um e do' p u s.1 q va r).mpr t⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Uniform
end
