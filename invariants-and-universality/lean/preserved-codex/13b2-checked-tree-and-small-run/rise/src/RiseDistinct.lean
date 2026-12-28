import RiseSecondUncountable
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

variable {V₁ V₂ D₂ α₁ α₂ σ₀ σ₁ : V.obj}

def Minus (V : ZFCModel.{0}) (Q L U α n p : V.obj) :=
  ∀ q, V.mem q Q → V.atPair L q p → ¬HasValue V Q L U α n q

def PickSign (V : ZFCModel.{0}) (Q L U α i D : V.obj) :=
  ∀ p, V.mem p D ↔ V.mem p Q ∧ (HasValue V Q L U α i p ∨ Minus V Q L U α i p)

def ForcesSame (V : ZFCModel.{0}) (Q L U o α β p : V.obj) :=
  ∀ i q, V.mem i o → V.mem q Q → V.atPair L q p →
    ∃ z, V.mem z Q ∧ V.atPair L z q ∧
      ((HasValue V Q L U α i z ∧ HasValue V Q L U β i z) ∨
        (Minus V Q L U α i z ∧ Minus V Q L U β i z))

theorem has_down (u : OrderOn V Q L) (j : V.mem q Q) (l : V.atPair L q p)
    (h : HasValue V Q L U α i p) : HasValue V Q L U α i q := by
  obtain ⟨_,rfl,b,t,w,a,c⟩ := h
  exact ⟨_,rfl,j,_,w,a,u.transitive _ _ _ j b w l c⟩

theorem minus_down (u : OrderOn V Q L) (j : V.mem q Q) (k : V.mem p Q) (l : V.atPair L q p)
    (h : Minus V Q L U α i p) : Minus V Q L U α i q :=
  fun _ a b => h _ a (u.transitive _ _ _ a j k b l)

theorem signed_dense (u : OrderOn V Q L) (w : PickSign V Q L U α i D) : DenseOn V Q L D := by
  refine ⟨fun _ h => ((w _).mp h).1,?_⟩
  intro p t
  by_cases k : Minus V Q L U α i p
  · exact ⟨_,(w _).mpr ⟨t,.inr k⟩,u.refl _ t⟩
  unfold Minus at k
  push Not at k
  obtain ⟨_,a,c,z⟩ := k
  exact ⟨_,(w _).mpr ⟨a,.inl z⟩,c⟩

theorem sign_list (V : ZFCModel.{0}) (Q L U α : V.obj) :
    ∃ S, Count V S ∧ ∀ i, V.mem i V.omega → ∃ D, V.mem D S ∧ PickSign V Q L U α i D := by
  obtain ⟨T,r⟩ := V.relate V.omega Q (push U (V.env α))
    (fun s => ∃ t, t = V.ordered (s 3) (s 0) ∧ V.atPair (s 2) t (s 1)) (by int16410)
  obtain ⟨f,g,S,m,b,c,y⟩ := schedule V Q L T
  refine ⟨S,c,?_⟩
  intro i h
  obtain ⟨v,w⟩ := y _ h
  have z (p) : V.mem p (V.app f i) ↔ HasValue V Q L U α i p := by
    rw [v]
    constructor
    · rintro ⟨a,q,d,l,t⟩
      obtain ⟨x,k,e⟩ := (r.2 _ _ h d).mp l
      exact ⟨x,k,a,q,d,e,t⟩
    rintro ⟨x,k,a,q,d,e,t⟩
    exact ⟨a,q,d,(r.2 _ _ h d).mpr ⟨x,k,e⟩,t⟩
  refine ⟨_,(b.2 _ h).1,?_⟩
  intro p
  unfold Minus
  rw [w]
  simp only [z]

end IU13B2.Dyadic.InternalTree.Rise
