import IU1772UniformTruth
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


def Answers (N O U A T k x : ZFSet.{u}) :=
  split N k fun c v => ∃ w ∈ A, Pushes O U v x w ∧ pair c w ∈ T

def candidates (N O U A C T : ZFSet.{u}) :=
  pairSep (Answers N O U A T) (prod C A) U

theorem candidates_mem (W : Space N) (o : Digits O) (om : O ∈ N)
    (um : U ∈ N) (am : A ∈ N) (cm : C ∈ N) (tm : T ∈ N) :
    candidates N O U A C T ∈ N := by
  have v := (((two om um).cons am).cons tm).cons (W.down om (o.mem 0))
  exact relation W (W.prod cm am) um v _ (splitTest W Slot.new.up
    (fun z c v => ∃ w ∈ A, Pushes O U v z.1 w ∧ pair c w ∈ T)
    (Test.someIn W (parameter v 2).up.up.up.up
      ((pushesTest W (parameter v 0).up.up.up.up.up (parameter v 3).up.up.up.up.up
        (parameter v 4).up.up.up.up.up Slot.new.up Slot.new.up.up.up Slot.new).and
       (Test.edge W Slot.new.up.up Slot.new (parameter v 1).up.up.up.up.up))))

def CorrectTruth (U A C T : ZFSet.{u}) :=
  ∀ c ∈ C, ∀ v ∈ A, ∀ φ, Encodes c φ → ∀ a, Stores v a →
    (pair c v ∈ T ↔ Holds U a φ)

theorem candidates_read (W : Space N) (o : Digits O) (om : O ∈ N) (um : U ∈ N)
    (e : Envs N O U A) (cm : C ∈ N) (tr : CorrectTruth U A C T)
    (cc : c ∈ C) (va : v ∈ A) {φ : Sentence} (h : Encodes c φ)
    {a : Nat → ZFSet.{u}} (r : Stores v a) :
    pair (pair c v) x ∈ candidates N O U A C T ↔ x ∈ U ∧ Holds U (push x a) φ := by
  unfold candidates Answers
  rw [rel_pair,split_iff]
  constructor
  · rintro ⟨_,xu,_,_,w,wa,b,q⟩
    exact ⟨xu,(tr _ cc _ wa _ h _ (push_stores o e va wa xu r b)).mp q⟩
  rintro ⟨xu,m⟩
  obtain ⟨w,wa,k⟩ := has_push W o om um e va xu
  exact ⟨pair_mem_prod.mpr ⟨cc,va⟩,xu,W.down cm cc,W.down e.1 va,
    w,wa,k,(tr _ cc _ wa _ h _ (push_stores o e va wa xu r k)).mpr m⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Uniform
end
