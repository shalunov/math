import IU1772UniformRecursion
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


theorem ins_inj {a b c : ZFSet.{u}} (e : ins l x y = ins a b c) :
    l = a ∧ x = b ∧ y = c :=
  ⟨(pair_inj.mp e).1,pair_inj.mp (pair_inj.mp e).2⟩

theorem instruction (p : Prefix O d F) (hi : i ∈ d) (h : pair i (ins l x y) ∈ F) :
    Eval O U A F S i v ↔ Effect O U A S v l x y := by
  constructor
  · rintro ⟨a,_,b,_,c,_,f,_,q⟩
    obtain ⟨rfl,rfl,rfl⟩ := ins_inj ((p.1.2 _ hi).unique h f)
    exact q
  intro q
  obtain ⟨a,ao,b,bo,c,co,f,r⟩ := p.2 _ hi
  obtain ⟨rfl,rfl,rfl⟩ := ins_inj ((p.1.2 _ hi).unique h f)
  exact ⟨_,ao,_,bo,_,co,f,r,q⟩

theorem parsed_truth (W : Space N) (o : Digits O) (om : O ∈ N) (um : U ∈ N)
    (e : Envs N O U A) (do' : d ∈ O) (p : Prefix O d F) (c : Correct O U A F d S)
    {φ : Sentence} (hi : i ∈ d) (q : Parse F i φ) (ov : v ∈ A)
    {a : Nat → ZFSet.{u}} (r : Stores v a) :
    pair i v ∈ S ↔ Holds U a φ := by
  have down := (o.1.sub do').1
  induction φ generalizing i v a with
  | eq j k =>
    have h : pair i (ins (num 0) (num j) (num k)) ∈ F := q
    rw [c _ hi _ ov,instruction p hi h]
    simp [Effect,digit_eq,Holds]
    have fn := ((e.2 _).mp ov).2
    exact ⟨fun ⟨_,_,b,d⟩ => ((r.iff fn o j).mp b).symm.trans ((r.iff fn o k).mp d),
      fun eq => ⟨_,r.in_U fn j,r j,(r.iff fn o k).mpr eq⟩⟩
  | mem j k =>
    have h : pair i (ins (num 1) (num j) (num k)) ∈ F := q
    rw [c _ hi _ ov,instruction p hi h]
    simp [Effect,digit_eq,Holds]
    have fn := ((e.2 _).mp ov).2
    constructor
    · rintro ⟨x,_,y,_,b,d,m⟩
      rw [(r.iff fn o j).mp b,(r.iff fn o k).mp d] at m
      exact m
    exact fun l => ⟨_,r.in_U fn j,_,r.in_U fn k,r j,r k,l⟩
  | conj φ ψ h k =>
    rw [Parse] at q
    obtain ⟨x,l,y,m,b,f,g⟩ := q
    rw [c _ hi _ ov,instruction p hi b]
    simp [Effect,digit_eq,Holds,h (down _ hi _ l) f ov r,k (down _ hi _ m) g ov r]
  | neg φ h =>
    rw [Parse] at q
    obtain ⟨x,l,y,b,f⟩ := q
    rw [c _ hi _ ov,instruction p hi b]
    simp [Effect,digit_eq,Holds,h (down _ hi _ l) f ov r]
  | ex φ h =>
    rw [Parse] at q
    obtain ⟨x,l,y,b,f⟩ := q
    rw [c _ hi _ ov,instruction p hi b]
    simp [Effect,digit_eq,Holds]
    constructor
    · rintro ⟨z,zu,w,wa,k,m⟩
      exact ⟨z,zu,(h (down _ hi _ l) f wa (push_stores o e ov wa zu r k)).mp m⟩
    rintro ⟨z,zu,u⟩
    obtain ⟨w,wa,k⟩ := has_push W o om um e ov zu
    exact ⟨z,zu,w,wa,k,(h (down _ hi _ l) f wa (push_stores o e ov wa zu r k)).mpr u⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Uniform
end
