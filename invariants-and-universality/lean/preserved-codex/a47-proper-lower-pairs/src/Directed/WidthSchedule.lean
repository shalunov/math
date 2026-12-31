import Directed.InitialList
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

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

theorem freeze_lists (ad : AD M) (g : DegreeMap J) (h : Coded F)
    (s : Sampler μ) (P C : Real M) :
    ∃ B, TLe C B ∧ ∀ Y, TLe B Y → ∀ j n, AE (fun X =>
      possible J F μ P B j n X ↔ possible J F μ P Y j n X) := by
  let L₀ := fun i B => possible J F μ P B (lo i) (hi i)
  have r : Precision L₀ := fun i b x => possibleD g h s P b i.lo i.hi x
  have v (i X Y) (e : degree X = degree Y) (Z) : L₀ i X Z ↔ L₀ i Y Z := by
    obtain ⟨a,b⟩ := (degree_eq _ _).mp e
    exact ⟨possible_down b,possible_down a⟩
  obtain ⟨A,r⟩ := freeze_events ad r v
  refine ⟨join C A,join_l _ _,fun Y t j n => ?_⟩
  have a := (r _ (join_r C A) (cp j n)).both (r Y ((join_r _ _).trans t) (cp j n))
  simp only [L₀,lo_cp,hi_cp] at a
  exact a.mono fun _ p => p.1.symm.trans p.2

theorem route_available (ad : AD M) (g : DegreeMap J) (h : Coded F)
    (s : Sampler μ) (u : Positive (safe U))
    (v : ∀ j X, safe U X → ∃ n, n ≤ w₀ j ∧ possible J F μ P B j n X)
    (t : ∀ j n, AE (fun X => possible J F μ P B j n X ↔ possible J F μ P Y j n X)) :
    Available J F (fun R => μ (route (safe U) R)) w₀ P Y := by
  have a : Region M (safe U) := fun x => (openR U 0 x).neg
  intro j l
  let L₀ := fun n X => possible J F μ P B j n X ↔ possible J F μ P Y j n X
  have p : ChoiceDef M L₀ := fun i x => (possibleD g h s P (RV.const B) (Num.const j) i x).iff
    (possibleD g h s P (RV.const Y) (Num.const j) i x)
  have q : Region M (fun X => ∀ n, L₀ n X) := by
    intro Γ A _ x
    apply D.allN
    exact p (Num.norm (V.last _)) x.up
  apply ((route_hits ad a u).both (route_pull ad q (all_fair ad p (t j)) (safe U))).mono
  rintro R ⟨x,y⟩ b
  obtain ⟨n,w,e⟩ := v j _ x
  obtain ⟨T,f,m,I,r,c⟩ := (y n).mp e l b
  refine ⟨T,f,n,I,m,w,?_,c⟩
  intro i z
  obtain ⟨b₀,f₀,t₀⟩ := r i z
  have k := join_congr P (route_degree (safe U) R)
  exact ⟨b₀,f₀.trans k,(join_congr _ k).symm.trans t₀⟩

theorem width_schedule (ad : AD M) (g : DegreeMap J) (h : Coded F)
    (s : Sampler μ) (P C : Real M)
    (u : ∀ B, TLe C B → ∀ j, 0 < j → AE (fun R => ∀ b, ∃ T, TLe b T ∧
      ∃ n, listedAt J F μ P B R T j n)) :
    ∃ U B, ∃ w : Fn M, TLe C B ∧ Positive (safe U) ∧ Inside w ∧ (∀ j, 0 < w j) ∧
      Sampler (fun R => μ (route (safe U) R)) ∧
      ∀ Y, TLe B Y → Available J F (fun R => μ (route (safe U) R)) w P Y := by
  obtain ⟨B,b,t⟩ := freeze_lists ad g h s P C
  have r : Requests M (possible J F μ P B) := fun i n x => possibleD g h s P (RV.const B) i n x
  have z (i) : AE (fun X => ∃ n, possible J F μ P B i n X) := by
    by_cases l : 0 < i
    · exact (u B b i l).mono fun _ v => one_size ad g h s v
    exact certain fun _ => ⟨0,fun y => (l y).elim⟩
  obtain ⟨U,w,a,d,p,v⟩ := compact_widths ad r z
  exact ⟨U,B,w,b,a,d,p,fun x y => s (routeD (E:=safe U) (fun r => (openR U 0 r).neg) x) y,
    fun Y y => route_available ad g h s a v (t Y y)⟩

end Observation

end Directed
