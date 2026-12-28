import RelayLiftConflict
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

theorem lift_single [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (m : Mounted s N₀ Y₀ U₀ S₀)
    (v : vertical V B) (a : Circuit V X Y Z F) (u : V.mem i X) (d : Grid V π)
    (c : compiled V X Y K π i k) (w : constraints V D) (b : V.Map k (C V) D)
    (trace : TraceCondition (Cross.graph sys.iter.orderOn) Q₀ R₀ B k τ p) :
    readerConclusion sys B Q₀ R₀ := by
  by_contra fail
  have sm : Count V V.empty := sub_bound (fun _ i => (V.laws.empty_spec _ i).elim)
  let M := Cross.graph sys.iter.orderOn
  obtain ⟨_,_,_,A,U,f,_,re,cmp,_,_,_,_,ed,name,_,l,req⟩ :=
    aligned_selection sys M sm φ V.empty τ [p]
  obtain ⟨j,j₀,j₁⟩ := own_height re.pick.1.c re.height
  obtain ⟨Q,cut⟩ := cut_exists V P (V.app f V.omegaTwo)
  obtain ⟨q,R,σ,_,_,α,data,records,read,forward⟩ :=
    re.written sys req cut trace.1 (l _ List.mem_cons_self) M ed name
      (fun _ g i => (trace.2 g i).1)
  obtain ⟨_,_,_,cnt,st,ss,tables,slots⟩ := clean_packet re.pick.1.c records
  obtain ⟨r,x,y,rejected⟩ := pick_failure sys s m v a u d c w b cut j j₀ (Cross.graph _)
    data.start read fail
  obtain ⟨_,_,_,_,_,_,_,re',cmp',aux,req',small,top,sub,r₀,q₀,a₀,get,_,failure⟩ :=
    aligned_failure_hull sys cut (Cross.graph _) j₁ w b rejected cnt φ V.empty [A,U,R,σ]
  exact re.lift_conflict re' sys s m cmp cmp' aux req'
    (tables.larger (fun _ i => sub _ (st _ i))) (slots.larger (fun _ i => sub _ (ss _ i)))
    (get A (by simp)) (get U (by simp)) (get R (by simp)) top small cut data forward rejected
    r₀ q₀ a₀ (get σ (by simp)) failure trace

end IU13B2.Dyadic.InternalTree.Loom
