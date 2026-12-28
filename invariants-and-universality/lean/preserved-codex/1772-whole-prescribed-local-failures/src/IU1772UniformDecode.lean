import IU1772UniformSyntax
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


def Parse (F i : ZFSet.{u}) : Sentence → Prop
  | .eq a b => pair i (ins (num 0) (num a) (num b)) ∈ F
  | .mem a b => pair i (ins (num 1) (num a) (num b)) ∈ F
  | .conj φ ψ => ∃ x ∈ i, ∃ y ∈ i, pair i (ins (num 2) x y) ∈ F ∧ Parse F x φ ∧ Parse F y ψ
  | .neg φ => ∃ x ∈ i, ∃ y, pair i (ins (num 3) x y) ∈ F ∧ Parse F x φ
  | .ex φ => ∃ x ∈ i, ∃ y, pair i (ins (num 4) x y) ∈ F ∧ Parse F x φ

def Encodes (c : ZFSet.{u}) (φ : Sentence) := ∃ i F, c = pair i F ∧ Parse F i φ

theorem parse_mono (sub : F ⊆ g) {φ : Sentence} (p : Parse F i φ) : Parse g i φ := by
  induction φ generalizing i with
  | eq _ _ => exact sub p
  | mem _ _ => exact sub p
  | conj _ _ l r =>
    obtain ⟨x,k,y,m,h,u,v⟩ := p
    exact ⟨x,k,y,m,sub h,l u,r v⟩
  | neg _ l =>
    obtain ⟨x,k,y,h,u⟩ := p
    exact ⟨x,k,y,sub h,l u⟩
  | ex _ l =>
    obtain ⟨x,k,y,h,u⟩ := p
    exact ⟨x,k,y,sub h,l u⟩

theorem parses (o : Digits O) (dm : d ∈ O) (p : Prefix O d F) (it : i ∈ d) :
    ∃ φ, Parse F i φ := by
  induction i using ZFSet.inductionOn with
  | _ i ih =>
    obtain ⟨l,_,x,xo,y,yo,e,h⟩ := p.2 i it
    rcases h with rfl|rfl|⟨rfl,xm,ym⟩|⟨rfl,xm⟩|⟨rfl,xm⟩
    · obtain ⟨a,rfl⟩ := (o.2 _).mp xo
      obtain ⟨b,rfl⟩ := (o.2 _).mp yo
      exact ⟨.eq a b,e⟩
    · obtain ⟨a,rfl⟩ := (o.2 _).mp xo
      obtain ⟨b,rfl⟩ := (o.2 _).mp yo
      exact ⟨.mem a b,e⟩
    · obtain ⟨φ,l⟩ := ih _ xm (o.1.2.1 _ dm _ it _ xm)
      obtain ⟨ψ,r⟩ := ih _ ym (o.1.2.1 _ dm _ it _ ym)
      exact ⟨.conj φ ψ,x,xm,y,ym,e,l,r⟩
    · obtain ⟨φ,l⟩ := ih _ xm (o.1.2.1 _ dm _ it _ xm)
      exact ⟨.neg φ,x,xm,y,e,l⟩
    obtain ⟨φ,l⟩ := ih _ xm (o.1.2.1 _ dm _ it _ xm)
    exact ⟨.ex φ,x,xm,y,e,l⟩

theorem decoded (o : Digits O) (c : Scripts N O C)
    (pairs : ∀ z ∈ C, ∃ k F, z = pair k F) (m : z ∈ C) : ∃ φ, Encodes z φ := by
  obtain ⟨k,F,rfl⟩ := pairs _ m
  obtain ⟨_,_,_,h,s,p⟩ := (c.2 _ _).mp m
  obtain ⟨φ,r⟩ := parses o h p s.1
  exact ⟨φ,k,F,rfl,r⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Uniform
end
