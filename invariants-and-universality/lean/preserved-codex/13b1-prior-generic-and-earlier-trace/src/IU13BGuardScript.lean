import IU13BGuardCode

namespace IU13B1.Guard
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
open IU13B1.Sparse IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective.Candidate
open IU11121.Forcing.Syntax
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 4000000
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ l g o z₀ : M.obj}
open IU13B1.Motion IU13B1.Supports IU13B1.TraceName
variable {L : Presentation P} {a₀ e₀ p₀ z₁ u₀ v₀ x₀ b₀ : M.obj} {yes : Bool} {θ : Formula}
open IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree
variable {b' t' : N.obj}
variable {Q c₀ S₀ L₀ D₀ Q₀ H₀ F₀ P₀ K₀ A₀ : M.obj} {φ ψ : Formula}
variable {l₀ : List Formula} {params : List M.obj}
open InternalTree.SyntaxAll IU13B1.Tail
variable {J P₁ L₁ T₁ D₁ : M.obj}
open IU13B1.Digit IU13B2.Dyadic.InternalTree.Construction
variable {u₁ u₂ u₃ u₄ u₅ u₆ w₁ w₂ w₃ π₁ v₁ v₂ v₃ a₁ d₁ d₂ e₁ e₂ j₁ j₂ b₁ b₂ : M.obj}

def Script (M : ZFCModel.{0}) (C E D b t K w : M.obj) :=
  ∃ o A l u X S d R Y H, Ticks M o ∧ M.Map l o A ∧ Image M o w u X S d R ∧
    Chart M u Y ∧ Diagonal M o H ∧ Page M o C E D l Y b ∧ Page M o C E D l H t ∧
      Permit M o C E D l X S d R t K

theorem upScript (M : ZFCModel.{0}) (C E D b t K w : Nat) :
    Up M (fun s => Script M (s C) (s E) (s D) (s b) (s t) (s K) (s w)) := by
  unfold Script
  iterate 10 apply Up.some
  exact (upTicks M 9).both ((upMap M 7 9 8).both ((upImage M 9 (w+10) 6 5 4 3 2).both
    ((upChart M 6 1).both ((upDiagonal M 9 0).both
      ((upPage M 9 (C+10) (E+10) (D+10) 7 1 (b+10)).both
      ((upPage M 9 (C+10) (E+10) (D+10) 7 0 (t+10)).both
      (upPermit M 9 (C+10) (E+10) (D+10) 7 5 4 3 2 (t+10) (K+10))))))))

def Traced (M : ZFCModel.{0}) (T C E b t K π v X Y d r l : M.obj) :=
  Readback M T C E b t π v l ∧
  ∀ (N : ZFCModel.{0}) (ι : Inclusion M N) I Z, Induced M T C E Z → Visible ι I Z →
    Z.Nonempty → N.mem (interpret N I (ι.j t)) (interpret N I (ι.j K)) →
      Pass M π d r X Y (Stream M l Z)

theorem Script.trace (sc : Script M C E D b t K w) (z : Code M π v X Y d r w)
    (g : Grid M π) (hd : real M d) (o' : Ordered M C E) (s : M.sub D T) :
    ∃ A l, M.Map l M.omega A ∧ Traced M T C E b t K π v X Y d r l := by
  obtain ⟨o,A,l,u,X',S,d',R,B,H,tic,m,a,y,diag,p,q,h⟩ := sc
  obtain rfl := only tic
  obtain ⟨rfl,rfl,orig,s₁,s₂⟩ := z.read a
  obtain ⟨u',k⟩ := Digit.diagonal g
  obtain ⟨R₀,e,f⟩ := orig
  refine ⟨A,l,m,?_,?_⟩
  · intro N ι I Z j c nz
    exact ⟨(lines_iff k).mp (q.read (diag.as_bits k) m j c nz o' s),
      p.read (e.transfer y f) m j c nz o' s⟩
  rintro N ι I Z j c ⟨_,n⟩ lt
  exact h.pass (j.localize o' s) m n c lt s₁ s₂ hd

end IU13B1.Guard
