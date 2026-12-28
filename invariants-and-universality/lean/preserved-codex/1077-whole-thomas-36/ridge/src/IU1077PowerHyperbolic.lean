import IU1077BendFour
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

variable {g w : L.Q} {C δ : ℕ} (hg : ¬ IsOfFinOrder g)
  (eq : zpowers w = axisGroup g) (hh : (metric L).FourPoint δ) (line : (metric L).LinearAxis w C)

variable {D : Type} [Group D] (f : L.Q →* D)

include h hg eq hh line
/-- The actual quotient word metric satisfies the four-point inequality.
The bound depends on the finite diameter of the image of a filled axis. -/
theorem power_hyperbolic (V : Alphabet D) (pr : (metric L).Projects V f)
    {n : ℕ} (he : f.ker = normalClosure ({w^n} : Set L.Q))
    (hn : 2*(100*(metric L).span w C δ + 100*(metric L).span w C δ)*(metric L).width δ < n) :
    ∃ δ', V.FourPoint δ' := by
  let W := metric L
  have z : w^n ∈ f.ker := by rw [he]; exact subset_normalClosure rfl
  have fin : IsOfFinOrder (f w) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n,by omega,by rw [← map_pow]; exact MonoidHom.mem_ker.mp z⟩
  obtain ⟨M,diam⟩ := track_diameter (f := f) V fin
  let K := W.shade w C δ M
  refine ⟨_,V.bends_four (K := 2*K) ?_⟩
  intro x y z p mark
  by_contra! far
  obtain ⟨a,ha,_⟩ := lift_from pr 1 x
  obtain ⟨u,hu,o⟩ := lift_from pr a p
  obtain ⟨b,hb,l⟩ := lift_from pr u y
  obtain ⟨d,hd,m⟩ := lift_from pr b z
  obtain ⟨t,ht,r⟩ := lift_from pr d x
  have ab : W.d a u + W.d u b = V.d (f a) (f b) := by
    rw [o,l,ha,hu,hb,mark]
  have opt : W.d a b = V.d (f a) (f b) :=
    le_antisymm ((W.d_triangle ..).trans ab.le) (project_le pr _ _)
  have bad : W.Detour V f w C δ K u a b b d d t t :=
    ⟨ab.trans opt.symm,opt,W.bridge_self ..,⟨by rw [m,hd],by rw [hu,hb,hd]; exact far.1⟩,
      W.bridge_self ..,⟨by rw [r,ht],by rw [hu,hd,ht]; exact far.2⟩,
      W.bridge_self ..,ht.trans ha.symm⟩
  obtain ⟨a',b',c',d',e',l',t',q,min⟩ := minimize_detour bad
  have j := shortest_closes h hg eq hh line f V pr he hn q min
  subst t'
  exact closed_hexagon pr hh line diam q

end
end IU1077.Cap.Filling
