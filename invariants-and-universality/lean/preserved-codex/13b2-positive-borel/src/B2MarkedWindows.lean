import B2MarkedLetters
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}
variable {𝒥 : V.obj → Prop}
variable {p₀ : V.obj}
variable {w w' p q r₁ r₂ θ ζ₀ ζ₁ ζ₂ ω ℓ h₄ : V.obj}
variable {𝒥₀ : V.obj → Prop} {C₀ O₀ S₀ E₀ W₀ G₀ q₀ g₀ a₄ a₅ a₆ : V.obj}

variable {h k₀ t₄ η₁ η₂ t₅ G₁ : V.obj} {u' v' α' y' : N₀.obj}

variable {ℐ : V.obj → Prop} {Z₂ Z₃ Λ Γ : V.obj}

def addressCode (π X d j k : Nat) : SharpBoundedFormula :=
  .someMem X ((sharpBOrdered 0 (d+1) (j+1)).and (sharpBAtPair (π+1) 0 (k+1)))

theorem addressCode.sat (s : Nat → V.obj) (π X d j k : Nat) (h : s X = twiceUnion V (s π)) :
    (addressCode π X d j k).sat V s ↔ Address V (s π) (s d) (s j) (s k) := by
  simp only [addressCode,SharpBoundedFormula.sat_someMem,SharpBoundedFormula.sat_and,
    sharp_bordered_sat,sharp_bat_pair_sat,push,h]
  exact ⟨fun ⟨x,_,g₀,t₀⟩ => ⟨x,g₀,t₀⟩,fun ⟨x,g₀,t₀⟩ => ⟨x,twiceUnion.left t₀,g₀,t₀⟩⟩

def seenCode (K X Y n a i : Nat) : SharpBoundedFormula :=
  .someMem n (.someMem (Y+1) ((bitsCode (a+2) 1 0).and
    (.someMem (X+2) ((sharpBOrdered 0 2 1).and (sharpBAtPair (K+3) (i+3) 0)))))

theorem seenCode.sat (s : Nat → V.obj) (K X Y n a i : Nat)
    (h : s X = twiceUnion V (s K)) (k : s Y = twiceUnion V (s X)) :
    (seenCode K X Y n a i).sat V s ↔ visibleAt V (s K) (s n) (s a) (s i) := by
  simp only [seenCode,SharpBoundedFormula.sat_someMem,SharpBoundedFormula.sat_and,
    sharp_bordered_sat,sharp_bat_pair_sat,bitsCode.sat,push,k,h]
  constructor
  · rintro ⟨m,v,u,_,t,z,_,g₀,j⟩
    exact ⟨m,u,v,t,z,g₀,j⟩
  rintro ⟨m,u,v,t,z,rfl,j⟩
  have l := twiceUnion.right j
  exact ⟨m,v,u,twiceUnion.right l,t,_,l,rfl,j⟩

def matchCode (π X d n x a : Nat) : SharpBoundedFormula :=
  .allMem n (.allMem (n+1) (.imp (addressCode (π+2) (X+2) (d+2) 1 0)
    ((SharpBoundedFormula.imp (.mem 1 (x+2)) (.mem 0 (a+2))).and
     (.imp (.mem 0 (a+2)) (.mem 1 (x+2))))))

theorem matchCode.sat (s : Nat → V.obj) (π X d n x a : Nat) (h : s X = twiceUnion V (s π)) :
    (matchCode π X d n x a).sat V s ↔ matchWindow V (s π) (s d) (s n) (s x) (s a) := by
  unfold matchCode
  simp only [SharpBoundedFormula.sat,SharpBoundedFormula.sat_and,push]
  exact ⟨fun v i j m k t => by
    have l := v i m j k ((addressCode.sat (V := V) (push j (push i s)) (π+2) (X+2)
      (d+2) 1 0 h).mpr t)
    exact ⟨l.1,l.2⟩,fun w i m j k t => by
    have l := w i j m k ((addressCode.sat (V := V) (push j (push i s)) (π+2) (X+2)
      (d+2) 1 0 h).mp t)
    exact ⟨l.mp,l.mpr⟩⟩


end IU13B2.Dyadic.InternalTree.Loom
