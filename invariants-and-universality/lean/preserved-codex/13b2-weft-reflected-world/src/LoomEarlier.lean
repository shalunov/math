import LoomWorkbook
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


variable {θ ζ : Formula} {Γ : V.obj}

def Decoded (V : ZFCModel.{0}) (e : Inclusion V E) (G : Set V.obj)
    (θ : Formula) (Γ a x : V.obj) (r : E.obj) :=
  E.mem r (C E) ∧ ∀ n, V.mem n V.omega → (E.mem (e.j n) r ↔ ∃ p ∈ G, Yes V θ Γ a x n p)

def At (V : ZFCModel.{0}) (e : Inclusion V E) (G : Set V.obj)
    (θ : Formula) (π Γ a x : V.obj) (t : E.obj) :=
  ∃ r, Decoded V e G θ Γ a x r ∧ Execute E E.omega E.empty E.one (e.j π) r t

theorem signal_change (M Z : Presentation O) (x n : V.obj) (h : O.valid p) :
    Signal V θ M.carrier M.edges U F p x n ↔ Signal V θ Z.carrier Z.edges U F p x n := by
  have eq := V.laws.ext M.carrier Z.carrier fun y => (M.valid _).trans (Z.valid y).symm
  unfold Signal
  simp only [M.edge,Z.edge,eq,interpret_iff M _ _ h,interpret_iff Z _ _ h]

theorem unpack (h : Workbook V φ θ P L π k Γ)
    (sys : System V P L T D₀ φ ψ) (c : Encodes θ Printed) (s : Cross.Stage V P L T D₀ Q R a) :
    ∃ N U F, Sheet s.site π k N U F ∧
      ∀ (ζ : Formula) x n p, Yes V ζ Γ a x n p ↔
        V.mem p Q ∧ Signal V ζ s.site.carrier s.site.edges U F p x n := by
  obtain ⟨_,m,v⟩ := h
  obtain ⟨Q',D,U,F,N,j,q,b,z,t⟩ := v _ s.here
  obtain rfl := cut_unique q s.left
  let M : Presentation (internalOrder (cut_order s.it.orderOn q)) :=
    ⟨Q',D,fun _ => Iff.rfl,fun _ _ => b _ _⟩
  refine ⟨N,U,F,from_certificate M s.site sys.firstCode c z t,?_⟩
  intro α x n p
  refine (yes_iff m s.here j).trans ?_
  constructor
  · intro i
    have ⟨_,_,_,_,_,l,_⟩ := i
    have w := ((M.edge _ _).mp l).1
    exact ⟨w,(signal_change M s.site _ _ w).mp i⟩
  exact fun i => (signal_change M s.site _ _ i.1).mpr i.2

theorem recast {t : E.obj}
    (h : ∀ (ζ : Formula) x n p, Yes V ζ Γ a x n p ↔ V.mem p Q ∧ Signal V ζ X D U F p x n) :
    ReadAt V e (Cross.segment V G Q) θ π X D U F x t ↔ At V e G θ π Γ a x t := by
  unfold ReadAt At Drawn Decoded Cross.segment
  refine exists_congr fun r => and_congr_left fun _ => and_congr_right fun _ =>
    forall_congr' fun n => imp_congr_right fun _ => iff_congr Iff.rfl ?_
  exact ⟨fun ⟨p,⟨i,l⟩,z⟩ => ⟨_,i,(h _ _ _ _).mpr ⟨l,z⟩⟩,fun ⟨p,i,z⟩ =>
    ⟨_,⟨i,((h _ _ _ _).mp z).1⟩,((h _ _ _ _).mp z).2⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
