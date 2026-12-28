import RiseTransport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}
variable {h : V.obj}

open Reading
variable {π τ₀ : V.obj} {forms : List Formula}

variable {Γ Γ₀ Γ₁ Ω₀ Ω₁ Φ₀ Φ₁ Δ Ξ : V.obj}

variable {A₁ A₂ F₁ F₂ U₁ U₂ E₁ E₂ T₁ T₂ d₁ d₂ w₁ w₂ : V.obj}

variable {W₀ W₁ W₂ W₃ W₄ W₅ W₆ W₇ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ : V.obj}

theorem draw_rows (b' : Bool) (Y : V.obj) (m : V.Map f V.omega A) :
    ∃ D, RowPart V b' Y f D := by
  obtain ⟨T,t⟩ := V.cartesian Y V.omega
  obtain ⟨D,h⟩ := V.cut T (push Y (V.env f)) (fun s => ∃ a i p, s 0 = V.ordered a i ∧
    V.mem a (s 1) ∧ V.atPair (s 2) i p ∧ (if b' then early V p a else support V p a))
    (by cases b' <;> unfold early support <;> int16410)
  refine ⟨D,fun z => (h z).trans ⟨And.right,fun k => ⟨?_,k⟩⟩⟩
  obtain ⟨a,i,p,rfl,j,l,_⟩ := k
  exact (product_entry t _ _).mpr ⟨j,(pair_domain m l).1⟩

theorem draw_bits (θ : Formula) (b' : Bool) (P L Γ Y : V.obj) (m : V.Map f V.omega A) :
    ∃ U, BitPart V θ b' P L Γ V.omega Y f U := by
  obtain ⟨X,x⟩ := V.cartesian Y V.omega
  obtain ⟨B,b⟩ := V.cartesian V.omega V.omega
  obtain ⟨T,t⟩ := V.cartesian X B
  let pred := fun M : ZFCModel.{0} => fun s : Nat → M.obj =>
    ∃ a i j k p t u, Quad M (s 0) a i j k ∧ M.mem a (s 1) ∧ M.mem k (s 2) ∧
      M.atPair (s 3) i p ∧ M.atPair (s 3) j t ∧ M.atPair p a u ∧
      (if b' then Yes M θ (s 4) a u k t else No M θ (s 5) (s 6) (s 4) a u k t)
  obtain ⟨_,w⟩ := (show Uniform pred by
    unfold pred Quad
    cases b' <;> repeat first | apply yesF | apply noF | apply SyntaxAll.entryF | apply memF
                              | apply pairF | apply con | apply exF)
  obtain ⟨D,h⟩ := V.cut T (push Y (push V.omega (push f (push Γ (push P (V.env L)))))) (pred V) ⟨_,w V⟩
  refine ⟨D,fun z => (h z).trans ⟨And.right,fun k => ⟨?_,k⟩⟩⟩
  obtain ⟨a,i,j,k,p,q,u,⟨_,_,rfl,rfl,rfl⟩,a₀,k₀,i₀,j₀,_⟩ := k
  exact (product_entry t _ _).mpr ⟨(product_entry x _ _).mpr ⟨a₀,(pair_domain m i₀).1⟩,
    (product_entry b _ _).mpr ⟨(pair_domain m j₀).1,k₀⟩⟩

theorem draw (θ : Formula) (P L Γ β n : V.obj) (m : V.Map f V.omega A) :
    ∃ Z, Profile V θ P L Γ V.omega A f β n Z := by
  obtain ⟨Y,y⟩ := V.cut A (V.env β) (fun s => V.mem (s 0) (s 1)) (by int16410)
  obtain ⟨U,h⟩ := V.cut V.omega (push f (V.env P)) (fun s =>
    ∃ x, V.atPair (s 1) (s 0) x ∧ V.mem x (s 2)) (by int16410)
  have a : Admitted V P f U := fun i => (h i).trans
    ⟨And.right,fun k => ⟨(pair_domain m (Classical.choose_spec k).1).1,k⟩⟩
  obtain ⟨_,d⟩ := draw_rows true Y m
  obtain ⟨_,e⟩ := draw_rows false Y m
  obtain ⟨_,r⟩ := draw_bits θ true P L Γ Y m
  obtain ⟨_,s⟩ := draw_bits θ false P L Γ Y m
  exact ⟨_,_,_,_,_,_,_,_,_,_,⟨_,_,rfl,rfl,rfl⟩,rfl,rfl,rfl,y,a,d,e,r,s⟩

end IU13B2.Dyadic.InternalTree.Rise
