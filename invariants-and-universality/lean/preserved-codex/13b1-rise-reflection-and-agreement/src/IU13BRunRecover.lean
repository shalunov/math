import IU13BRunPull

namespace IU13B1.RealRun
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b c f i j k χ x y z : V.obj}
variable {E F R L P N D Q p q r d s t u v w n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000


theorem recover {K E' : ZFCModel.{0}} (u : Inclusion V K) (v : Inclusion V E') (j : Inclusion K E')
    (k : ∀ x, j.j (u.j x) = v.j x)
    {r' : K.obj} {W' : E'.obj} (p : Pairing V H)
    (y : SyntaxTree.Represents E' E'.omega (C E') (v.j H) E'.empty (E'.succ E'.one)
      E'.empty (j.j r') W') :
    ∃ t b U, (∀ D, K.mem D t ↔ CantorOpen K D) ∧ Generated K (C K) t b ∧
      K.mem U b ∧ ∀ x, real K x → (E'.mem (j.j x) W' ↔ K.mem x U) := by
  obtain ⟨t,b,h,s⟩ := cantor_events K
  obtain ⟨U,m,x⟩ := SyntaxTree.recover j (g := K.succ (K.succ K.empty)) (u := K.empty) (r := r')
    (W' := W') h s (pairing_image u p) K.laws.infinity.1.1 (by
      rw [k,j.succ,j.succ,j.zero]
      exact y)
  exact ⟨t,b,U,h,s,m,x⟩

theorem reflect_event (sys : System V P L T D φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    {B T' W : (extension M g).obj}
    (top : ∀ U, (extension M g).mem U T' ↔ CantorOpen (extension M g) U)
    (s : Generated (extension M g) (C (extension M g)) T' B)
    (event : (extension M g).mem W B) :
    let E := extension M g
    let v := checkInclusion M g
    ∃ Z S H r δ, output E E.omegaTwo E.omegaOne E.omega Z ∧ Stationary E S ∧ Pairing V H ∧
      real E r ∧ E.mem δ E.omegaTwo ∧
      SyntaxTree.Represents E E.omega (C E) (v.j H) E.empty (E.succ E.one) E.empty r W ∧
      (∀ β, E.mem β S → E.mem δ β → Occurs E Z β r) ∧
      Pulls sys M g Z S ∧
      ∃ Y R U, CutsAt V P R ∧ V.Product V.omega P Y ∧ E.Map Z E.omegaTwo U ∧ ListAt sys M g Y R Z := by
  intro E v
  obtain ⟨Y,R,x,y,Z,U,m,l,o,cover⟩ := stage_list sys hc M g
  obtain ⟨S,a,b⟩ := pulls sys hc M g x y m l
  obtain ⟨H,p⟩ := pairing_exists V
  obtain ⟨r,h,k⟩ := SyntaxTree.encode (pairing_image v p) (Candidate.tags E)
    ((SyntaxTree.characterization top s _).mp event)
  obtain ⟨δ,i,u⟩ := cover _ h
  exact ⟨Z,S,H,r,δ,o,a,p,h,i,k,fun _ j z => u.later (a.1 _ j) z,b,Y,R,U,x,y,m,l⟩

end IU13B1.RealRun
