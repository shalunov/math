import LoomCard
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
variable {φ ψ : Formula} {D₀ : V.obj} {O : IU11121.Forcing.Order V.toSets}


def Drawn (V : ZFCModel.{0}) (e : Inclusion V E) (G : Set V.obj)
    (θ : Formula) (Q D U F x : V.obj) (r : E.obj) :=
  E.mem r (C E) ∧ ∀ n, V.mem n V.omega →
    (E.mem (e.j n) r ↔ ∃ p ∈ G, Signal V θ Q D U F p x n)

theorem drawn_unique {r t : E.obj} (h : Drawn V e G φ Q D U F x r)
    (z : Drawn V e G φ Q D U F x t) : r = t := by
  apply E.laws.ext
  intro i
  by_cases v : E.mem i E.omega
  · obtain ⟨_,a,rfl⟩ := (digit e _).mp v
    exact (h.2 _ a).trans (z.2 _ a).symm
  exact iff_of_false (fun m => v ((E.laws.power_spec _ _).mp h.1 _ m))
    (fun m => v ((E.laws.power_spec _ _).mp z.1 _ m))

def Sheet (M : Presentation O) (π k N U F : V.obj) :=
  CarrierName M N ∧ Screen V M.carrier M.edges V.empty U ∧ (∃ B, V.Map F U B) ∧
    Libraries M π k N U F

theorem stage_sheet [Countable V.obj] (sys : System V P L T D₀ φ ψ) (p : Grid V π)
    (k : V.obj) (s : Cross.Stage V P L T D₀ Q R a) : ∃ N U F, Sheet s.site π k N U F := by
  obtain ⟨N,_,_,h⟩ := Construction.refresh sys s.here s.left
  have d : CarrierName s.site N := by
    intro G g A
    obtain ⟨_,j,_⟩ := h g A
    exact ⟨_,j⟩
  obtain ⟨_,_,_,b,u,v⟩ := libraries s.site ((s.site.valid V.empty).mpr (blank_at sys.iter s.left)) p k d
  exact ⟨_,_,_,d,b,⟨_,u⟩,v⟩

theorem draw_entry {θ : Formula} (l : Encodes θ Rise.Light)
    (M : Presentation O) (w : Sheet M π k N U F) (g : Generic O G)
    (h : V.empty ∈ G) (p : (extension M g).mem (g.name x) (g.name N)) :
    let E := extension M g
    let e := checkInclusion M g
    ∃ r, Drawn V e G θ M.carrier M.edges U F x r ∧
      Entry E E.omega (C E) E.empty E.one (e.j π) (e.j k) (g.name x) r := by
  intro E e
  obtain ⟨_,s,⟨_,m⟩,a⟩ := w
  obtain ⟨t,i,j⟩ := selected M g h s
  obtain ⟨r,u,d⟩ := lights (a g t i j) p
  exact ⟨r,⟨u.1,fun _ _ => (d _).trans (signal_iff M l m s g i j)⟩,u⟩

end IU13B2.Dyadic.InternalTree.Loom
