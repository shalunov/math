import IU1636NodeEquality
import IU1636BorelWitnesses

/-! Moving row and column labels for the named product, using exactly
the square in the final extension. -/
noncomputable section
namespace IU.Model1636.Hosts.Semi.Nodes
open Steps IU1632 IU1645 IU.Root.Ch17.JointGroups.Boundary SemigroupTests
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {E : Theory A} {D : Table A}
variable {p q : A} {G : Semi A} {x y o : Point A} {U : Ultra A}
abbrev Binary (A : Type) [CompleteBooleanAlgebra A] := WeakHost A (Fin 2) lam
def pair {J : Type} (x y : J) (k : Fin 2) : J := if k = 0 then x else y
def decoded (H : Binary A) : Table A := fun U i j =>
  chosen (H.run (pair (Test.atom i) (Test.atom j))) U

def visible (x : Point A) (U : Ultra A) := U.holds (x.piece (chosen x U))
theorem visit (x : Point A) (hp : ⊥ < p) :
    ∃ q : A, ⊥ < q ∧ q ≤ p ∧ ∀ U : Ultra A, U.holds q → visible x U := by
  obtain ⟨q,hq,hqp,i,hi⟩ := decide_point x hp
  refine ⟨q,hq,hqp,fun U hu => ?_⟩
  have h := U.up hi hu
  unfold visible
  rwa [chosen_at h]

structure LabelsFor (D : Table A) (G : Semi A) (p : A) (o : Point A) where
  σ : V ≃ V
  l : Point A → Point A
  r : Point A → Point A
  origin : ∀ U : Ultra A, U.holds p → visible o U ∧ σ (chosen o U) = z
  loc : ∀ q ≤ p, ∀ x y, q ≤ x.agree y → q ≤ (l x).agree (l y) ⊓ (r x).agree (r y)
  raw : ∀ q ≤ p, ∀ x y, G.has q x → G.has q y → ∀ U : Ultra A, U.holds q →
    visible (l x) U → visible (r y) U → visible (G.mul x y) U →
    D U (chosen (l x) U) (chosen (r y) U) = σ (chosen (G.mul x y) U)

theorem label (H : Binary A)
    (ha : ∀ t : Square → Point A, ∃ g : Lab A (Fin 2) lam lam,
      ∀ u : Square, H.run (fun i => g i (u i)) = t u)
    (hg : G.Models p E o) (hp : ⊥ < p) :
    ∃ q : A, ⊥ < q ∧ q ≤ p ∧ Nonempty (LabelsFor (decoded H) G q o) := by
  obtain ⟨q,hq,hqp,i,hi⟩ := decide_point o hp
  let σ := Equiv.swap i z
  obtain ⟨g,hg'⟩ := ha (fun u => Test.project σ (G.mul (Test.atom (u 0)) (Test.atom (u 1))))
  let a (k : Fin 2) (x : Point A) := x.mix (g k)
  have hc (k : Fin 2) (x y : Point A) : x.agree y ≤ (a k x).agree (a k y) :=
    iSup_le fun i => Test.trans (inf_le_left.trans (x.mix_at _ _))
      (rev (inf_le_right.trans (y.mix_at _ _)))
  refine ⟨q,hq,hqp,⟨⟨σ,a 0,a 1,?_,?_,?_⟩⟩⟩
  · intro U hu
    have h := U.up hi hu
    unfold visible
    rw [chosen_at h]
    exact ⟨h,Equiv.swap_apply_left _ _⟩
  · exact fun _ _ x y e => e.trans (le_inf (hc 0 x y) (hc 1 x y))
  · intro b hb x y hx hy U hu h1 h2 h3
    let v := pair (a 0 x) (a 1 y)
    let w : Fin 2 → Point A := pair (Test.atom (chosen (a 0 x) U)) (Test.atom (chosen (a 1 y) U))
    have hm : b ≤ (H.run v).agree (Test.project σ (G.mul x y)) := by
      refine TG.casesName (Equiv.refl V) b x fun c hcb j hj =>
        TG.casesName (Equiv.refl V) c y fun d hdc k hk => ?_
      have hd := hdc.trans hcb
      have htop := H.congr d v (fun n => g n (pair j k n)) (by
        intro n
        fin_cases n
        · exact (hdc.trans hj.piece).trans (x.mix_at (g 0) j)
        · exact hk.piece.trans (y.mix_at (g 1) k))
      rw [hg' (pair j k)] at htop
      exact Test.trans htop (rev ((hg.mul_congr d (hd.trans (hb.trans hqp)) x y
        (Test.atom j) (Test.atom k) (hd.trans hx) (hd.trans hy)
        ((hdc.trans hj.piece).trans_eq (Test.atom_at x j).symm)
        (hk.piece.trans_eq (Test.atom_at y k).symm)).trans (Test.project_congr σ _ _)))
    have hℓ := H.congr ((a 0 x).piece (chosen (a 0 x) U) ⊓ (a 1 y).piece (chosen (a 1 y) U)) v w
      (by
        intro n
        fin_cases n
        · exact inf_le_left.trans_eq (Test.atom_at _ _).symm
        · exact inf_le_right.trans_eq (Test.atom_at _ _).symm)
    have ht := (G.mul x y).mix_at (fun j => Test.atom (σ j)) (chosen (G.mul x y) U)
    have he : U.holds ((H.run w).agree (Test.atom (σ (chosen (G.mul x y) U)))) :=
      U.up (Test.trans (rev inf_le_left) (Test.trans (inf_le_right.trans inf_le_left)
        (inf_le_right.trans inf_le_right)))
        (U.meet (U.up hℓ (U.meet h1 h2)) (U.meet (U.up hm hu) (U.up ht h3)))
    rw [Test.atom_at] at he
    exact chosen_at he

namespace LabelsFor
variable (a : LabelsFor D G p o)
def tagAt (x : Point A) (U : Ultra A) : Label lam :=
  (a.σ (chosen x U),chosen (a.l x) U,chosen (a.r x) U)
def node (E : Theory A) (x : Point A) : Space E D := fun U =>
  if U.holds (G.square p x) then .ann (a.σ (chosen x U)) else .gen (a.tagAt x U)
def good (x : Point A) (U : Ultra A) : Prop :=
  visible x U ∧ visible (a.l x) U ∧ visible (a.r x) U

theorem find (x : Point A) (hp : ⊥ < q) :
    ∃ b : A, ⊥ < b ∧ b ≤ q ∧ ∀ U : Ultra A, U.holds b → a.good x U := by
  obtain ⟨r,hr,hrq,h₁⟩ := visit x hp
  obtain ⟨c,hc,hcr,h₂⟩ := visit (a.l x) hr
  obtain ⟨b,hb,hbc,h₃⟩ := visit (a.r x) hc
  exact ⟨b,hb,hbc.trans (hcr.trans hrq),fun U hu =>
    ⟨h₁ U (U.up (hbc.trans hcr) hu),h₂ U (U.up hbc hu),h₃ U hu⟩⟩

theorem locate (B : Host E D) (x : Point A) :
    ∃ b, B.Represents p (a.node E x) b := by
  refine B.localName p _ (fun q hq _ => ?_)
  obtain ⟨r,hr,hrq,i,hi⟩ := decide_point x hq
  by_cases hs : ⊥ < r ⊓ G.square p x
  · refine ⟨_,hs,inf_le_left.trans hrq,.inl (a.σ i),fun U hu => ?_⟩
    rw [node,ite_eq_left (U.up inf_le_right hu),chosen_at (U.up (inf_le_left.trans hi) hu)]
    rfl
  · have hn : r ≤ (G.square p x)ᶜ := le_compl_iff_disjoint_right.mpr
      (disjoint_iff_inf_le.mpr (by by_contra hh; exact hs (lt_iff_le_not_ge.mpr ⟨bot_le,hh⟩)))
    obtain ⟨c,hc,hcr,j,hj⟩ := decide_point (a.l x) hr
    obtain ⟨d,hd,hdc,k,hk⟩ := decide_point (a.r x) hc
    refine ⟨_,hd,hdc.trans (hcr.trans hrq),.inr (a.σ i,j,k),fun U hu => ?_⟩
    have hu' := U.up (hdc.trans hcr) hu
    rw [node,ite_eq_right ((U.neg _).mp (U.up hn hu')),tagAt,chosen_at (U.up hi hu'),
      chosen_at (U.up (hdc.trans hj) hu),chosen_at (U.up hk hu)]
    rfl

end LabelsFor
end IU.Model1636.Hosts.Semi.Nodes
