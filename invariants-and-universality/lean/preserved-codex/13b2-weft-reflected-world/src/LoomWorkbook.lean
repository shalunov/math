import LoomPlan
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


variable {θ : Formula} {Γ : V.obj}

def Workbook (V : ZFCModel.{0}) (φ θ : Formula) (P L π k Γ : V.obj) :=
  ∃ X, V.Map Γ V.omegaTwo X ∧ ∀ a, V.mem a V.omegaTwo →
    Charted V φ θ P L V.omega V.empty (key V π k) a (V.app Γ a)

theorem workbook [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (e : Encodes θ Printed) (d : Grid V π) (k : V.obj) : ∃ Γ, Workbook V φ θ P L π k Γ := by
  let r : GroundRelation V := fun s => Charted V φ θ (s 0) (s 1) (s 2) (s 3) (s 4)
  have t : InternallyCodedRelation V r := fun ι x y =>
    charted_def V φ θ (ι 0) (ι 1) (ι 2) (ι 3) (ι 4) x y
  let h := push P (push L (push V.omega (push V.empty (V.env (key V π k)))))
  obtain ⟨B,y⟩ := ground_internal_witness_bound (ground_transitive_cover V) t h V.omegaTwo
  obtain ⟨_,u⟩ := V.relate V.omegaTwo B h
    (fun s => Charted V φ θ (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1)) (by apply charted_def)
  obtain ⟨Γ,m,f⟩ := select u (fun x i => y _ i (charted_at sys e d k x))
  exact ⟨Γ,B,m,f⟩

theorem screen_change (M Z : Presentation O) (u : Screen V M.carrier M.edges b U) :
    Screen V Z.carrier Z.edges b U := by
  have eq := V.laws.ext M.carrier Z.carrier fun x => (M.valid _).trans (Z.valid x).symm
  unfold Screen Bank13B2.anti Bank13B2.common at *
  simp only [M.edge,eq] at u
  simpa only [Z.edge] using u

theorem from_certificate (M Z : Presentation O) (code : Describes Condition φ)
    (e : Encodes θ Printed) (c : Chosen V φ M.carrier M.edges V.omega V.empty N)
    (r : Receives V θ M.carrier M.edges V.empty (key V π k) N U F) :
    Sheet Z π k N U F := by
  obtain ⟨s,B,o,m,h,z⟩ := r
  refine ⟨chosen_carrier M Z code c,screen_change M Z s,⟨_,m⟩,?_⟩
  intro G g t b l E j
  have p := dense_value M g b (fun _ v => z _ _ _ l (m.2 _ l).2 v)
  have q := (e E (g.name ∘ Arg V (V.app F t) N o)).mp p
  change Printed E (g.name (V.app F t)) (g.name N) (g.name o) at q
  have eq := V.laws.ext M.carrier Z.carrier fun x => (M.valid _).trans (Z.valid x).symm
  rw [eq] at h
  have a := (check_eq Z g h).symm.trans (key_up j π k)
  rw [a] at q
  exact printed_iff.mp q

end IU13B2.Dyadic.InternalTree.Loom
