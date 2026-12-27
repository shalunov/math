import IU13B1FinalNames
import IU13B1OmegaTwo
import IU13B1Parameter
import IU13B1ColumnCorrection

/-! A single ground stationary set works for both restriction properties.
Its image remains stationary and admits the internal parameter argument.
This lemma uses the actual supplied iteration, its chain bound, and
preservation of ω₁. It does not construct them. -/
namespace IU13B1.Names
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU16410.ZFCModel.Columns13B1
open IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)

def Uniform (F : ZFCModel.{0}) (S B : F.obj) :=
  ∀ f, F.Map f S (F.power F.omega) →
    (∀ a, F.mem a S → ∃ b i, F.mem b a ∧ F.mem i F.omegaOne ∧
      row F B b i = F.app f a) →
    ∃ b T v X, F.mem b F.omegaTwo ∧ Reflection.Stationary F T ∧ F.sub T S ∧
      (∀ a, F.mem a T → F.mem b a ∧ ∃ i, F.mem i F.omegaOne ∧ row F B b i = F.app f a) ∧
      F.mem v (F.power F.omega) ∧ F.sub X T ∧ unbounded F X ∧
      ∀ a, F.mem a X → F.app f a = v

def Correction {E F : ZFCModel.{0}} (j : Inclusion E F) (C : F.obj) :=
  ∃ I w, E.Product E.omega E.omega I ∧ E.Map w I E.omega ∧ E.InjOn w I ∧
    ∀ D, E.sub D (E.power E.omega) → E.AtMost D E.omega →
      ∃ c, E.mem c (E.power E.omega) ∧
        ∀ x d, E.mem x (E.power E.omega) → E.mem d (E.power E.omega) →
          (lookup E w c x d ↔ E.mem x D ∧ F.app C (j.j x) = j.j d)

theorem simultaneous (e : Inclusion M (extension A g)) (same : ∀ x, e.j x = check A g x)
    (one : e.j M.omegaOne = (extension A g).omegaOne)
    {T D : M.obj} (it : Iteration M A.carrier A.edges T D)
    (cc : Bank13B2.chain M A.carrier A.edges)
    (hg : Meets M A.carrier A.edges (fun p => p ∈ G))
    (B Y C : (extension A g).obj)
    (z : output (extension A g) (e.j M.omegaTwo) (e.j M.omegaOne) (extension A g).omega B)
    (inc : increasing e B)
    (c : (extension A g).Map C ((extension A g).power (extension A g).omega)
      ((extension A g).power (extension A g).omega)) :
    let F := extension A g
    e.j M.omegaTwo = F.omegaTwo ∧ ∃ V S, M.Map V M.omegaTwo M.omegaTwo ∧
      Reflection.Stationary M S ∧ Reflection.Stationary F (e.j S) ∧ Uniform F (e.j S) B ∧
      (∀ a, M.mem a S ↔ M.mem a M.omegaTwo ∧ closedUnder M V a ∧ M.Cofinality M.omegaOne a) ∧
      ∀ a, M.mem a S → ∀ Q, Cut M A.carrier a Q →
        Meets M Q A.edges (fun p => p ∈ G ∧ M.mem p Q) ∧
        ∀ (E : ZFCModel.{0}) (f : Inclusion M E) (j : Inclusion E F),
          (∀ x, j.j (f.j x) = e.j x) → ∀ H, (∀ p, M.mem p Q → (E.mem (f.j p) H ↔ p ∈ G)) →
          earlier e B a j → Correction j C ∧ ∃ R L, E.Rel (E.power E.omega) (E.power E.omega) R
            (fun v w => F.atPair Y (j.j v) (j.j w)) ∧
            E.Map L (E.power E.omega) (E.power E.omega) ∧
            ∀ v, E.mem v (E.power E.omega) → j.j (E.app L v) = F.app C (j.j v) := by
  intro F
  have two := second A g e same one it.orderOn cc hg
  obtain ⟨V,S,v,s,eq,t⟩ := restrictions A g e same it cc hg B Y C z inc c
  have fs := stationarity A g e same two it.orderOn cc hg s
  rw [one,two] at z
  refine ⟨two,V,S,v,s,fs,fun _ m => Reflection.fixed_real fs z m,eq,?_⟩
  intro a ha Q q
  refine ⟨(t a ha Q q).1,?_⟩
  intro E f j comm H trace old
  obtain ⟨R,L,r,m,d⟩ := (t a ha Q q).2 E f j comm H trace old
  exact ⟨final_correction j m d,R,L,r,m,d⟩

end IU13B1.Names
