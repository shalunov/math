import RR.ModelPruned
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
namespace Shift

variable {U : Real M → Prop} {E : Real M} {b : N M}

theorem compact_approx (d : Region M U) (l : Local m U)
    (e : ∀ x, U x → OpenAt E b x) :
    ∃ n, ∀ x, U x → stage E b n x := by
  let H := fun i x => m ≤ i ∧ (U x → stage E b i x)
  have u : ChoiceDef M H := fun i x => ((Num.const m).le i).and
    ((d x).imp (stageD (RV.const E) (Num.const _) i x))
  have v (i) : Local i (H i) := fun x y a t => ⟨t.1,fun p =>
    stageL E b i x y a (t.2 (l y x (fun j h => (a _ (tll h t.1)).symm) p))⟩
  have c (x) : ∃ i, H i x := by
    by_cases t : U x
    · obtain ⟨n,g⟩ := (covered E x b).mp (e x t)
      exact ⟨plus m n,leP _ _,fun _ => stage_mono (leQ _ _) x g⟩
    exact ⟨m,refl _,fun p => (t p).elim⟩
  obtain ⟨n,y⟩ := bounded_stage u v
    (fun _ _ z x h => ⟨ll h.1 z,fun a => stage_mono z x (h.2 a)⟩) c
  exact ⟨n,fun x => (y x).2⟩

theorem clopen_price (d : Region M U) (l : Local m U) (h : Thin U b) :
    stretch (size U m) b ≤ pow m := by
  obtain ⟨B,q,u⟩ := h
  obtain ⟨n,e⟩ := compact_approx d l u
  have s := size_mono d (stageR B b (plus m n)) (plus m n)
    (fun x p => stage_mono (leQ m n) _ (e x p))
  rw [size_scale d l] at s
  have v := ll (stretch_mono b s) ((bound_iff _ _).mp q (plus m n))
  rw [stretch_swap,pow,stretch_assoc] at v
  exact cancel_stretch v

theorem union_price (d : ChoiceDef M P) (l : nested P) (o : ∀ n, Overt (P n))
    (t : ∀ n, Thin (P n) b) : Thin (discarded P) b := by
  let R := fun w => ∀ x, InCyl x w → P (lo w) x
  let w := (Num.norm (V.root M)).hi
  let y := RV.view (V.last (base M))
  obtain ⟨V,c⟩ := mark_set (fun _ => R) (by
    apply allR; exact (inCylD y w.up).imp (d w.lo.up y))
  refine ⟨V,(bound_iff V b).mpr ?_,?_⟩
  · intro n
    have a : Thin (stage V b n) b := by
      apply (t n).sub
      rintro x ⟨u,g,r,p⟩
      exact l g _ ((c b u).mp r x p)
    exact clopen_price (stageR _ _ _) (stageL _ _ _) a
  rintro x ⟨n,h⟩
  obtain ⟨m,r⟩ := o n x h
  refine ⟨Cyl x (plus n m),(c b _).mpr ?_,own _ _⟩
  intro z u
  rw [Cyl,lo_tab]
  exact l (leP _ _) z (r z ((agreeCyl u).mono (leQ _ _)))

theorem thinD {I : Γ → N M} (d : ChoiceDef M P) (i : Num A I) (b : N M) :
    D A (fun t => Thin (P (I t)) b) := by
  apply D.exR
  exact IU821FO.costD d i.up (Num.const _) (RV.view (V.last _))

theorem empty_price (h : ∀ x, ¬ U x) (b : N M) : Thin U b := by
  have t : Region M (fun _ => False) := fun _ => D.no _
  have v : Local (M:=M) 0 (fun _ => False) := fun _ _ _ => id
  apply (Reading.clopen_thin (b:=b) t v ?_).sub (fun x p => h x p)
  have z : size (fun _ : Real M => False) 0 = 0 := by
    apply Card.value; apply Card.zero
    exact fun _ ⟨_,_,p⟩ => p
  rw [z,zero_stretch]
  exact zle _

/-- Entire size obligation reduced to a single finite clopen inequality. -/
def BudgetStep (m k b : N M) :=
  ∀ t, Thin (panel t) b → Thin (spill m k (panel t)) (S b)

theorem price_of_steps (a : BudgetStep m k b) (q : Bound E (S b)) (n : N M) :
    Thin (gone m k E (S b) n) b := by
  apply D.ind (r:=fun i => Thin (gone m k E (S b) i) b)
    (thinD (goneD _ _ _ _) (Num.norm (V.root M)) b) (empty_price (gone0 _ _ _ _) _) _ n
  intro i h
  have g : Thin (stage E (S b) i) (S b) := ⟨E,q,fun x => stage_open x⟩
  exact (g.either (a _ h)).sub fun x v => (goneS _ _ _ _ i x).mp v

theorem residue_price (a : BudgetStep m k b) (q : Bound E (S b)) :
    Thin (fun x => ¬ residue m k E (S b) x) b := by
  have d : ChoiceDef M (gone m k E (S b)) := goneD m k E (S b)
  exact (union_price d (fun l => gone_mono _ _ _ _ l)
    (fun i => (goneL _ _ _ _ i).overt) (price_of_steps a q)).sub
    (fun _ u => not_not.mp u)

end Shift
end Lottery
end Listing
end RR.Internal
