import Directed.Pool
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


variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
  {I D₀ : M.obj} {O : Real M}

def Available (J : Real M → M.obj) (F : Obs M) (μ : Real M → Real M → Real M)
    (w₀ : Fn M) (P B : Real M) :=
  ∀ j, 0 < j → AE (fun R => ∀ b, ∃ T, TLe b T ∧ Initial J F μ w₀ P B j R T)

namespace Design
variable {d : Design M}

theorem diagonal (d : Design M) (ad : AD M) (g : DegreeMap J) (q : Coded F)
    (f : ∀ x y, degree x = degree y → Same (F x) (F y))
    (s : Sampler μ) (w : Inside w₀)
    (low : ∀ X, TLe B X → ∃ U V, lowerPlan J Q X U V)
    (st : ∀ X, TLe B X → StableLabel J X ∧ StableAt F X)
    (m : ∀ X R, TLe B X → Root J P X R → d.Marginals X R)
    (u : Available J F μ w₀ P B) :
    ∃ k, AE (fun R => MartinLof P R ∧
      ∀ O, TLe (join k (join P R)) O → ∀ j, 0 < j → d.Reached J F μ w₀ P B Q j R O) := by
  have b (j) (v : 0 < j) : AE (fun R => ∀ b, ∃ T, TLe b T ∧ d.Reached J F μ w₀ P B Q j R T) := by
    apply ((random_ae P).both (u j v)).mono
    rintro R ⟨r,z⟩ b
    obtain ⟨T,e,n,I,h⟩ := z b
    have a := h.2.2.1
    obtain ⟨D₀,p⟩ := plans (I:=I) (n:=n) ad (fun i l => low _ (a i l).1)
    obtain ⟨Z,y⟩ := (visit_all (R:=R) ad g q f p (fun i l => st _ (a i l).1)
      (fun i l => m _ _ (a i l).1 ⟨r,(a i l).2.1⟩)).exists_mem
    exact ⟨join T (Program.readout Z d.bits),e.trans (join_l _ _),T,n,I,D₀,Z,h,rfl,y⟩
  obtain ⟨k,r⟩ := uniform_precision ad (d.reachedD g q s w P B Q)
    (d.reached_closed _ _ _ _ _ _ _) b P
  exact ⟨k,(random_ae P).both r⟩

theorem resolve_position (ad : AD M) (g : DegreeMap J)
    (h : High J P C) (p : TLe C B) (r : MartinLof P R)
    (low : ∀ X, TLe B X → ∃ U V, lowerPlan J Q X U V)
    (a : ∀ X R, TLe B X → Root J P X R → d.Alphabet X R)
    (x : Pool J F μ w₀ P B j R T n I)
    (e : degree (join T (Program.readout Z d.bits)) = degree O)
    (v : ∀ i, i < n → d.Visit J F Q (entry M I i) (entry M D₀ i) R Z) :
    Plans J Q I D₀ n ∧ ∃ ρ : Mixture M, ρ.width = n ∧
      (∀ Y, (∀ i, i < n → d.Good J F R (d.batch I R Y i)) →
        d.Result J F (μ R) P C B T R Y I n (w₀ j) j ρ) ∧
      d.Result J F (μ R) P C B T R Z I n (w₀ j) j ρ ∧
      (∀ i, i < n → ∀ t, inFiber J B (join P R) O (d.retained I R Z i t)) ∧
      d.Listed J P C Q O R Z I D₀ n := by
  obtain ⟨l,t,b,c⟩ := x
  have maskReady : Plans J Q I D₀ n := by
    intro i y
    obtain ⟨_,_,w⟩ := low _ (b i y).1
    exact ⟨w.1,(v i y).1⟩
  obtain ⟨ρ,z,u⟩ := d.rectangle_law ad h p r l t b c
  have good (i) (y : i < n) : d.Good J F R (d.batch I R Z i) :=
    (v i y).good (a _ _ (b i y).1 ⟨r,(b i y).2.1⟩)
  have y := u Z good
  refine ⟨maskReady,ρ,z,u,y,?_,?_⟩
  · intro i q₀ k
    obtain ⟨h₁,h₂,h₃⟩ := y.1 i q₀ k
    exact ⟨h₁,h₂,h₃.trans e⟩
  have w := listed ad g h p b maskReady good (fun i x => (v i x).prepared)
    (fun o i u k l => ((y.2.2.2.2.2.resolve_left o) i u k l).1)
  intro i l
  obtain ⟨G₀,E₀,f,⟨u,z,j,m⟩,s,t,r⟩ := w i l
  refine ⟨G₀,E₀,f,⟨u,z,fun _ _ _ _ q => (j _ _ _ _ q).trans e,m⟩,s,?_,r⟩
  intro k n b c w
  exact ⟨(t k n b c w).1.trans e,(t k n b c w).2⟩
end Design

end Directed
