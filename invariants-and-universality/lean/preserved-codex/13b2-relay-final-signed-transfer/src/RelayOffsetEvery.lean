import RelayOffsetTables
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

theorem every_residual_table [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (j : V.mem a V.omegaTwo) (c : Cut V P a Q)
    (N : Presentation (internalOrder (cut_order sys.iter.orderOn c)))
    (h : Generic (internalOrder (cut_order sys.iter.orderOn c)) I)
    (d : Cut V P i R) (i₀ : V.mem i V.omegaTwo) (a₀ : V.sub a i)
    {X : (extension N h).obj} (w : Residual V R a I (checkInclusion N h) X)
    {Z : Set (extension N h).obj}
    (b : Generic (internalOrder (w.orderOn (cut_order sys.iter.orderOn d))) Z)
    (B : Presentation (internalOrder (w.orderOn (cut_order sys.iter.orderOn d))))
    (U : Stock (extension B b)) :
    let e := checkInclusion N h
    DyadicTables (e.j T) (e.j D₀) (e.j i) B b U := by
  intro e
  obtain ⟨T',t,y⟩ := residual_slice sys.iter c d a₀
  obtain ⟨G,g,p,rfl⟩ := residual_recover t j y h w b
  obtain ⟨G',g',l⟩ := extend_cut sys.iter i₀ d g
  obtain ⟨R',u⟩ := cut_exists V P (V.succ i)
  obtain ⟨s,_,_,_,_,m⟩ := mount sys i₀ d u
  subst G
  obtain ⟨W⟩ := stock_exists (s.world g')
  obtain ⟨_,_,_,law,_⟩ := m.evaluated g' W
  have names {J} (h' : Generic (internalOrder (cut_order sys.iter.orderOn c)) J)
      (eq : segment V (segment V G' R) Q = J)
      {X' : (extension N h').obj} (w' : Residual V R a J (checkInclusion N h') X')
      (b' : Generic (internalOrder (w'.orderOn (cut_order sys.iter.orderOn d)))
        (imageFilter (checkInclusion N h') (segment V G' R)))
      (B' : Presentation (internalOrder (w'.orderOn (cut_order sys.iter.orderOn d))))
      (U' : Stock (extension B' b')) :
      DyadicTables ((checkInclusion N h').j T) ((checkInclusion N h').j D₀)
        ((checkInclusion N h').j i) B' b' U' := by
    subst J
    obtain ⟨_,k,surj,q,_,_,v,_,_⟩ := residual_names s.site (s.before g') N h' B' b'
    exact image_tables (checkInclusion N h') s.site (s.before g') law B' b' k surj
      (fun x => (v _).trans ((congrArg (interpret _ _) (q x)).trans (interpret_name s.site (s.before g') x))) U'
  exact names h p w b B U

end IU13B2.Dyadic.InternalTree.Loom
