import IU13BPriorFinite

namespace IU13B1.Prior
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}


open IU13B.ModelBT.Wadge.Projective.Short.Certificate

theorem descend_code (j : Inclusion V V') {h : V.obj}
    (p : Pairing V h)
    (w : ValidCode V' (j.j h) (j.j V.empty) (j.j (V.succ V.one)) (j.j r)) :
    ValidCode V h V.empty (V.succ V.one) r := by
  have z := Candidate.tags V
  obtain ⟨pt,_,Q,i,_,⟨n,k,d,c⟩,_⟩ := w
  obtain ⟨R,_,u⟩ := Candidate.decode V h V.empty r
  have nat (x) (y : V.mem x V.omega) := (SyntaxTree.digits j (j.j x)).mpr ⟨x,y,rfl⟩
  have m : SyntaxTree.Match j R Q := fun _ _ y z' =>
    (d _ _ (nat _ y) (nat _ z')).trans
      ((SyntaxTree.bit_image j p z.rel y z').trans (u _ _ y z').symm)
  have wf := SyntaxTree.descend j c m
  obtain ⟨i₀,ni,rfl⟩ := (SyntaxTree.digits j i).mp n
  obtain ⟨a,l⟩ := Candidate.total wf ni
  obtain ⟨W,v⟩ := SyntaxTree.total V.omega (V.power V.omega) a
  refine ⟨?_,W,R,i₀,a,⟨ni,(SyntaxTree.bit_image j p z.arg z.fst ni).mp k,u,wf⟩,l,v⟩
  intro x y hx hy b g
  exact j.inj _ _ (pt _ _ (nat _ hx) (nat _ hy) ((SyntaxTree.bit_image j p z.arg z.fst hx).mpr b)
    ((SyntaxTree.bit_image j p z.arg z.fst hy).mpr g))

theorem descend_real (j : Inclusion V V') (a : real V' (j.j r)) : real V r := by
  apply (V.laws.power_spec _ _).mpr
  intro i m
  have t := (V'.laws.power_spec _ _).mp a _ ((j.mem _ _).mpr m)
  rw [←j.natural,j.mem] at t
  exact t

end IU13B1.Prior
