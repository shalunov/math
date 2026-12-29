import PFJ.High
import PFJ.EdgeLaw

noncomputable section
open MeasureTheory Set Filter Function
open scoped Classical Topology
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.Chapter8.DegreeObstructions
open IUA41 PFJ.Cyclic

namespace PFJ.Tree

abbrev Grid (k : ℕ) := ℕ → Fin k → G
variable {k : ℕ} {I : Type} [Fintype I]

def pos (k : ℕ) : (ℕ × Fin k × Fin 3) ↪ ℕ :=
  (nonempty_embedding_nat _).some

def wrap (w : Grid k) : Cantor := fun n =>
  if hn : ∃ t, pos k t = n then
    let t := hn.choose
    Cyclic.bits 3 (w t.1 t.2.1) t.2.2
  else false

def unwrap (k : ℕ) (x : Cantor) : Grid k :=
  fun e i => (Cyclic.bits 3).symm fun j => x (pos k (e,i,j))

@[simp] theorem unwrap_wrap (w : Grid k) : unwrap k (wrap w) = w := by
  funext e i
  apply (Cyclic.bits 3).injective
  simp only [unwrap,Equiv.apply_symm_apply]
  funext j
  have h : ∃ t, pos k t = pos k (e,i,j) := ⟨_,rfl⟩
  simp only [wrap,dite_eq_left h,(pos k).injective h.choose_spec]

@[fun_prop] theorem wrap_cont : Continuous (wrap (k := k)) := by
  apply continuous_pi
  intro n
  unfold wrap
  split
  · exact (continuous_of_discreteTopology (f := fun a : G =>
      Cyclic.bits 3 a _)).comp ((continuous_apply _).comp (continuous_apply _))
  · exact continuous_const

@[fun_prop] theorem unwrap_cont : Continuous (unwrap k) := by
  refine continuous_pi fun e => continuous_pi fun i => ?_
  exact (continuous_of_discreteTopology (f := (Cyclic.bits 3).symm)).comp
    (continuous_pi fun j => continuous_apply (pos k (e,i,j)))

def merge (k : ℕ) (x : I → Cantor) : Grid k :=
  fun e i => Finset.univ.sup fun j => unwrap k (odd (x j)) e i

def addresses (x : I → Cantor) : I → Cantor := fun i => even (x i)

omit [Fintype I] in
@[fun_prop] theorem addresses_cont : Continuous (addresses (I := I)) :=
  continuous_pi fun i => cont_even.comp (continuous_apply i)

@[fun_prop] theorem merge_cont : Continuous (merge (I := I) k) := by
  refine continuous_pi fun e => continuous_pi fun i => ?_
  have c : Continuous (fun x : I → Cantor => fun j => unwrap k (odd (x j)) e i) :=
    continuous_pi fun j => (continuous_apply i).comp ((continuous_apply e).comp
      (unwrap_cont.comp (cont_odd.comp (continuous_apply j))))
  exact (continuous_of_discreteTopology (f := fun r : I → G => Finset.univ.sup r)).comp c

/-- A parameter tape beside the finite collection of oracle inputs. -/
theorem high_more (g : (I → Cantor) → Cantor → Cantor) (U : Set ((I → Cantor) × Cantor))
    (hg : ContinuousOn (uncurry g) U) :
    ∀ᶠ a in high, ∀ d, a ≼ d → ∀ x r, (x,r) ∈ U →
      (∀ i, actualDegree (x i) ≼ d) → actualDegree r ≼ d → actualDegree (g x r) ≼ d := by
  let v : (Option I → Cantor) → (I → Cantor) × Cantor := fun q => (q ∘ some, q none)
  have hv : Continuous v := (continuous_pi fun i => continuous_apply (some i)).prodMk
    (continuous_apply none)
  filter_upwards [high_many ((uncurry g) ∘ v) (v ⁻¹' U)
    (hg.comp hv.continuousOn (fun _ hx => hx))] with a ha
  intro d hd x r hx hy hr
  let q : Option I → Cantor := fun i => Option.elim i r x
  exact ha d hd q hx (by rintro (_ | i); exact hr; exact hy _)

theorem high_two (g : Cantor → Cantor → Cantor) (hg : Continuous (uncurry g)) :
    ∀ᶠ a in high, ∀ d, a ≼ d → ∀ x r, actualDegree x ≼ d → actualDegree r ≼ d →
      actualDegree (g x r) ≼ d := by
  filter_upwards [high_code (fun t => g (even t) (odd t)) univ
    (hg.comp (cont_even.prodMk cont_odd)).continuousOn] with a ha
  intro d hd x r hx hr
  have h := ha d hd (pair x r) (Set.mem_univ _) (by rw [← dj_real,dj_below]; exact ⟨hx,hr⟩)
  simpa only [even_pair,odd_pair] using h

end PFJ.Tree
