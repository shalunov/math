import RR.ModelDraws
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery

open Reading
variable {U W r : Real M} {a' : Real M} {t l b : N M}
variable {B : Bi M} {G : Real M → Prop} {H : Real M → Real M}

def parameter (B : Bi M) :=
  tape (fun p => if High B (lo p) (sample (hi p)) (lo (hi p)) then 1 else 0)

theorem parameter_bit (d : BiD B) (p : N M) :
    bit (parameter B) p = 1 ↔ High B (lo p) (sample (hi p)) (lo (hi p)) := by
  let t := Num.norm (V.root M)
  have h : Inside (fun p => if High B (lo p) (sample (hi p)) (lo (hi p))
      then (1 : N M) else 0) :=
    graph_exists (Num.cond (highD d t.lo (sampleD t.hi) t.hi.lo) (Num.const _) (Num.const _))
  by_cases l : High B (lo p) (sample (hi p)) (lo (hi p)) <;>
    simp only [parameter,h.bit_tape,l,ite_true,ite_false,b1,b0,Ne.symm nz]

theorem trigger_iff (d : BiD B) (i m : N M) (x : Real M) :
    Trigger (parameter B) i m x ↔ High B i x m := by
  rw [Trigger,parameter_bit d,lo_cp,hi_cp,show lo (Cyl x m) = m from lo_tab _ _]
  exact (high_congr (agreeCyl (sample_mem _)) B i).symm

def eighth (M : Model.{u}) : N M := S (S 1)

theorem parameter_reverse (ad : AD M) (a : Region M G)
    {g : Real M → Real M} (v : Field (fun x => (g x).v))
    (d : BiD B) (e : ∀ x, G x → ∀ y, B x y = visible g x) :
    Thin (fun x => G x ∧ ¬ Below (visible g x) (join (parameter B) (graph x))) (eighth M) :=
  (reverse ad a (visible_map v) (high_margins e (trigger_iff d))).sub
    fun _ t => ⟨t.1,fun u => t.2 ⟨decode M,u⟩⟩

theorem positive_intersection {E R : Real M} {g : Real M → Real M}
    (a : Thin (fun x => ¬G x) (eighth M))
    (h : ∀ x, G x → ¬AllOpen E x)
    (u : Thin (fun x => G x ∧ ¬ Below R (visible g x)) (eighth M))
    (v : Thin (fun x => G x ∧ ¬ Below (visible g x) (join R (graph x))) (eighth M)) :
    ¬Thin (fun x => ¬AllOpen E x ∧ Recovers g R x) (eighth M) := by
  intro w
  apply not_thin_univ M
  apply ((a.either u).either (v.either w)).sub
  intro x _
  by_cases t : G x
  · by_cases p : Below R (visible g x)
    · by_cases q : Below (visible g x) (join R (graph x))
      · exact .inr (.inr ⟨h x t,p,q⟩)
      exact .inr (.inl ⟨t,q⟩)
    exact .inl (.inr ⟨t,p⟩)
  exact .inl (.inl t)

theorem parameter_positive (ad : AD M) {g : Real M → Real M} {E : Real M}
    (a : Region M G) (v : Field (fun x => (g x).v))
    (d : BiD B) (e : ∀ x, G x → ∀ y, B x y = visible g x)
    (s : Thin (fun x => ¬G x) (eighth M)) (h : ∀ x, G x → ¬AllOpen E x)
    (u : Thin (fun x => G x ∧ ¬ Below (parameter B) (visible g x)) (eighth M)) :
    Positive (fun x => ¬AllOpen E x ∧ Recovers g (parameter B) x) :=
  ⟨eighth M,positive_intersection s h u (parameter_reverse ad a v d e)⟩

end Lottery

end Listing
end RR.Internal
