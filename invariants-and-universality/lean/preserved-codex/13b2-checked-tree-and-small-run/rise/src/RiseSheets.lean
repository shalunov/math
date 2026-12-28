import RiseCollision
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

def PaintSign (V : ZFCModel.{0}) (b' : Bool) (Q L U o α f X : V.obj) :=
  ∀ z, V.mem z X ↔ ∃ i j p, z = V.ordered i j ∧ V.mem i o ∧ V.atPair f j p ∧
    (if b' then HasValue V Q L U α i p else Minus V Q L U α i p)

theorem sheet (b' : Bool) (Q L U α : V.obj) (m : V.Map f V.omega A) (t : V.Product V.omega V.omega T) :
    ∃ X, V.mem X (V.power T) ∧ PaintSign V b' Q L U V.omega α f X := by
  obtain ⟨X,h⟩ := V.cut T (push Q (push L (push U (push V.omega (push α (V.env f))))))
    (fun s => ∃ i j p, s 0 = V.ordered i j ∧ V.mem i (s 4) ∧ V.atPair (s 6) j p ∧
      (if b' then HasValue V (s 1) (s 2) (s 3) (s 5) i p else Minus V (s 1) (s 2) (s 3) (s 5) i p))
    (by cases b' <;> unfold Minus HasValue Bank13B2.positive <;> int16410)
  refine ⟨X,(V.laws.power_spec _ _).mpr (fun _ i => ((h _).mp i).1),
    fun z => (h z).trans ⟨And.right,fun k => ⟨?_,k⟩⟩⟩
  obtain ⟨_,_,_,rfl,v,s,_⟩ := k
  exact (product_entry t _ _).mpr ⟨v,(pair_domain m s).1⟩

theorem sheet_transfer (b' : Bool) (x : PaintSign V b' Q L U V.omega α f X)
    (y : PaintSign V b' Q L U V.omega β g X) (l : V.Map g V.omega B)
    (i₀ : V.mem i V.omega) (d : Doubles V f g p q) :
    (if b' then HasValue V Q L U α i p else Minus V Q L U α i p) →
    (if b' then HasValue V Q L U β i q else Minus V Q L U β i q) := by
  intro h
  obtain ⟨_,k,w⟩ := d
  obtain ⟨_,_,_,u,_,j,r⟩ := (y _).mp ((x _).mpr ⟨_,_,_,rfl,i₀,k,h⟩)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) u
  obtain rfl := (map_at l w).symm.trans (map_at l j)
  exact r

def SheetCode (V : ZFCModel.{0}) (θ : Formula) (P L Γ H F o Q U J T p α K : V.obj) :=
  ∃ Z X Y W A f n J₁, J₁ = V.succ J ∧ K = V.ordered Z W ∧ W = V.ordered X Y ∧ V.sub X T ∧ V.sub Y T ∧
    Stamp V θ P L Γ H F o Q J₁ Z p A f n ∧ V.mem J A ∧
    (∀ i, V.mem i o → ∃ D, V.mem D A ∧ PickSign V Q L U α i D) ∧
    PaintSign V true Q L U o α f X ∧ PaintSign V false Q L U o α f Y

theorem dSheetCode (V : ZFCModel.{0}) (θ : Formula) (P L Γ H F o Q U J T p α K : Nat) :
    V.D (fun s => SheetCode V θ (s P) (s L) (s Γ) (s H) (s F) (s o) (s Q) (s U)
      (s J) (s T) (s p) (s α) (s K)) := by
  unfold SheetCode PaintSign PickSign Minus HasValue Bank13B2.positive
  repeat first | apply dStamp | apply ZFCModel.D.succEq | apply ZFCModel.D.atPair | apply ZFCModel.D.sub | apply ZFCModel.D.orderedEq
               | apply ZFCModel.D.iff | apply ZFCModel.D.neg | apply ZFCModel.D.imp | apply ZFCModel.D.either
               | apply ZFCModel.D.atom | apply ZFCModel.D.both | apply ZFCModel.D.every | apply ZFCModel.D.some

end IU13B2.Dyadic.InternalTree.Rise
