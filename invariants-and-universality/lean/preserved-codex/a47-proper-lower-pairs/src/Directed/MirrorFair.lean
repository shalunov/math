import Directed.UniformGap
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace PrefixGap
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
open Energy
variable {F G H₀ L U₀ V₀ : Real M → N M} {C₀ : Coins m} {φ ψ : Real M → Real M}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4400
variable {c : Coins m}
open Weight
open Wave
variable {A₁ A₂ B₁ B₂ : Weight c} {U₁ V₁ W₁ : Wave c}
open Product.Letter
variable {T₁ T₂ : Mirror M} {r r₁ r₂ : N M}

variable {D₀ : Real M → Prop}

theorem mirror_cyl (T : Mirror M) (X : Real M) (n : N M) :
    Cyl (T.run (sample (Cyl X n))) n = Cyl (T.run X) n :=
  (cyl_eq (T.near _ _ _ (agreeCyl (sample_mem _)))).symm

theorem mirror_size (T : Mirror M) (a : Region M D₀) (n : N M) :
    size (fun x => D₀ (T.run x)) n ≤ size D₀ n := by
  have d : Region M (fun x => D₀ (T.run x)) := fun x => a (T.read x)
  let g := fun w => Cyl (T.run (sample w)) n
  have i : Inside g :=
    graph_exists (cylD (T.read (sampleD (Num.norm (V.root M)))) (Num.const n))
  apply (size_card d n).le (size_card a n) i
  · rintro _ ⟨x,rfl,h⟩
    exact ⟨_,mirror_cyl T x n,h⟩
  rintro _ _ ⟨x,rfl,_⟩ ⟨y,rfl,_⟩ h
  have v := congrArg g h
  simp only [g,mirror_cyl,T.twice] at v
  exact v

theorem mirror_thin (T : Mirror M) (q : Thin D₀ k) : Thin (fun x => D₀ (T.run x)) k := by
  obtain ⟨B,b,h⟩ := q
  let E := fun n x => stage B k n (T.run x)
  have d : ChoiceDef M E := fun i x => stageD (RV.const B) (Num.const k) i (T.read x)
  have l (n) : Local n (E n) := fun _ _ a => stageL _ _ _ _ _ (T.near _ _ _ a)
  have t : nested E := fun i x a => stage_mono i _ a
  have v (n) : Thin (E n) k := by
    apply Reading.clopen_thin (n:=n) (fun x => d (Num.const _) x) (l _)
    have p : Thin (stage B k n) k := ⟨B,b,fun x => stage_open x⟩
    exact ll (stretch_mono _ (mirror_size T (stageR B k n) n))
      (clopen_price (stageR _ _ _) (stageL _ _ _) p)
  exact (union_price d t (fun i x u => ⟨i,fun y g => l i x y g u⟩) v).sub
    fun _ e => (covered _ _ _).mp (h _ e)

theorem mirror_action (T : Mirror M) : Predictor.PrefixAction T.run := by
  refine ⟨fun x => T.read x,?_,?_,fun _ _ _ => mirror_thin T⟩
  · intro x y n
    apply Iff.intro (T.near x y n)
    intro h
    simpa only [T.twice] using T.near _ _ _ h
  intro D d n _
  apply anti (mirror_size T d n)
  have p : Region M (fun x => D (T.run x)) := fun x => d (T.read x)
  simpa only [T.twice] using mirror_size (D₀:=fun x => D (T.run x)) T p n

end PrefixGap

end Directed
