import IU1772PrefixSite
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Anchor
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

abbrev Vector := ZFSet.{u} → ZFSet.{u} → Nat → ZFSet.{u}

def Template (M : ZFSet.{u}) (v : Vector.{u}) :=
  ∀ i, (∀ a b, v a b i = a) ∨ (∀ a b, v a b i = b) ∨
    ∃ c ∈ M, ∀ a b, v a b i = c

theorem subst_force {A : Type (u+1)} {V : (A → ZFSet.{u}) → Prop}
    {u₁ u₂ x p c o : A → ZFSet.{u}} {v : Vector.{u}}
    (h : Template M v) (a : Sentence) (hc : V c) (ho : V o)
    (var : ∀ {y}, y ∈ M → V (fun _ => y))
    (h₁ : V u₁) (h₂ : V u₂) (hx : V x) (hp : V p) :
    Defin M V (fun w => Forces M (c w) (o w) (p w) (push (x w) (v (u₁ w) (u₂ w))) a) := by
  refine def_force (v := fun w => push (x w) (v (u₁ w) (u₂ w))) a hc ho hp ?_
  rintro (_|j)
  · exact hx
  change V (fun w => v (u₁ w) (u₂ w) j)
  rcases h j with e|e|⟨z,m,e⟩
  · simp only [e]; exact h₁
  · simp only [e]; exact h₂
  · simp only [e]; exact var m

def Decision (P : InternalForcing M) (v : Vector.{u}) (a : Sentence)
    (u w z : ZFSet.{u}) :=
  ∃ x ∈ M, ∃ p ∈ M, z = pair x p ∧
    Forces M P.carrier P.orderCode p (push x (v u w)) a

def Cell (P : InternalForcing M) (F H : ZFSet.{u}) (v : Vector.{u}) (a : Sentence)
    (k z : ZFSet.{u}) :=
  ∃ i ∈ M, ∃ j ∈ M, ∃ u ∈ M, ∃ w ∈ M,
    k = pair i j ∧ pair i u ∈ F ∧ pair j w ∈ H ∧ Decision P v a u w z

theorem cell_test {A : Type (u+1)} {V : (A → ZFSet.{u}) → Prop} {k z : A → ZFSet.{u}}
    {v : Vector.{u}} (h : Template M v) (a : Sentence)
    (var : ∀ {y}, y ∈ M → V (fun _ => y)) (hk : V k) (hz : V z)
    (fm : F ∈ M) (hm : H ∈ M) : Defin M V (fun w => Cell P F H v a (k w) (z w)) := by
  have l {y} (y' : y ∈ M) : More (More (More (More V))) (fun _ => y) :=
    More.old (More.old (More.old (More.old (var y'))))
  exact .ex (.ex (.ex (.ex (.conj
    (.pairIs (More.old (More.old (More.old More.new))) (More.old (More.old More.new)) (More.old (More.old (More.old (More.old hk)))))
    (.conj (.edge (More.old (More.old (More.old More.new))) (More.old More.new) (l fm))
      (.conj (.edge (More.old (More.old More.new)) More.new (l hm))
        (.ex (.ex (.conj (.pairIs (More.old More.new) More.new
          (More.old (More.old (More.old (More.old (More.old (More.old hz)))))))
          (subst_force h a (More.old (More.old (l P.carrier_mem))) (More.old (More.old (l P.order_mem)))
            (fun y => More.old (More.old (l y))) (More.old (More.old (More.old More.new)))
              (More.old (More.old More.new)) (More.old More.new) More.new))))))))))

end MixedBV.Ground.Relative.Native.Signed.Fusion.Anchor
end
