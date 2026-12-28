import IU13BSupportLinked

namespace IU13B1.Supports
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}


/-- A total name which keeps the proposed code when it passes its
internal test, otherwise returning one fixed admissible ground code. -/
theorem normalize (M : Presentation Ω) {h : V.obj} (pair : Pairing V h) (ν : V.obj) :
    ∃ τ, ∀ {G}, ∀ g : Generic Ω G, Admits M g h τ ∧ (Admits M g h ν → g.name τ = g.name ν) := by
  obtain ⟨_,good,_⟩ := SyntaxTree.digit V.laws.infinity.1.1 (V.power V.omega)
  obtain ⟨r,hr,pt,rep⟩ := SyntaxTree.pointed pair (Candidate.tags V) good
  obtain ⟨φ,f₀⟩ := Sparse.good_formula
  obtain ⟨o,B,i⟩ := base_names M
  let val := fun x => (labels_total V M.carrier x).choose
  let s := push ν (push o (push B (push (val h) (push (val V.empty)
    (push (val (V.succ V.one)) (push (val V.empty) (V.env (val r))))))))
  let tst := IU11121.Extension.rename Nat.succ φ
  let gate := Syntax.either (Syntax.both tst (.mem 0 1)) (Syntax.both (.imp tst .bot) (.mem 0 8))
  obtain ⟨τ,z⟩ := TraceName.restrict M o gate s
  refine ⟨τ,?_⟩
  intro G g
  let j := checkInclusion M g
  let E := extension M g
  have eq (x : E.obj) : tst.holds g.mem (push x (g.name ∘ s)) ↔ Admits M g h ν := by
    refine (IU11121.Extension.renamed _ _ _ _).trans ((f₀ E _).trans ?_)
    change (g.mem (g.name ν) (g.name B) ∧
      SyntaxTree.Point E (g.name o) (j.j h) (j.j (V.succ V.one)) (j.j V.empty) (g.name ν) ∧
      ∃ D, SyntaxTree.Represents E (g.name o) (g.name B) (j.j h) (j.j V.empty)
        (j.j (V.succ V.one)) (j.j V.empty) (g.name ν) D) ↔ _
    rw [(i g).1,(i g).2]
    rfl
  have read (x : E.obj) : E.mem x (g.name τ) ↔ E.mem x E.omega ∧
      ((Admits M g h ν ∧ E.mem x (g.name ν)) ∨ (¬Admits M g h ν ∧ E.mem x (j.j r))) := by
    refine (z g x).trans ?_
    rw [(i g).1]
    let w : Nat → E.obj := push x (g.name ∘ s)
    refine and_congr Iff.rfl ((Syntax.holds_either E.toSets w
      (Syntax.both tst (.mem 0 1)) (Syntax.both (.imp tst .bot) (.mem 0 8))).trans ?_)
    exact or_congr ((Syntax.holds_both E.toSets w _ _).trans (and_congr (eq x) Iff.rfl))
      ((Syntax.holds_both E.toSets w _ _).trans (and_congr (not_congr (eq x)) Iff.rfl))
  by_cases a : Admits M g h ν
  · have w : g.name τ = g.name ν := E.laws.ext _ _ fun x =>
      (read x).trans (by simp only [a,true_and,not_true_eq_false,false_and,or_false]
                         exact and_iff_right_of_imp ((E.laws.power_spec _ _).mp a.1 x))
    refine ⟨?_,fun _ => w⟩
    unfold Admits
    simp only [w]
    exact a
  have hr' := real_image j hr
  have w : g.name τ = j.j r := E.laws.ext _ _ fun x =>
    (read x).trans (by simp only [a,false_and,not_false_eq_true,true_and,false_or]
                       exact and_iff_right_of_imp ((E.laws.power_spec _ _).mp hr' x))
  obtain ⟨W,r',_⟩ := SyntaxTree.upward j pair (Candidate.tags V) rep
  have k := Candidate.tags V
  refine ⟨?_,fun u => (a u).elim⟩
  unfold Admits
  simp only [w]
  exact ⟨hr',SyntaxTree.point_image j pair k.arg k.fst pt,W,r'⟩

end IU13B1.Supports
