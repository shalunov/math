import BGRows

/-! A countable guard for whether a tuple can be part of a compatible profile.
The guard is imposed on the full local word domain, including duplicate labels. -/
open Cardinal IU.Root.Packing InvariantsUniversality.KunenBorel InvariantsUniversality.BorelTensors IU.Root.Ch17.JointGroups
open scoped commutatorElement Classical Cardinal
universe u
noncomputable section
namespace InvariantsUniversality.Deletion.EquationalGroups.Blocks

variable {D W : Type u} [CommGroup D] [Group W]

structure Correct (r : W → Option D) : Prop where
  one : r 1 = some 1
  mul : ∀ x y, r x ≠ none → r y ≠ none →
    r (x*y) = some ((r x).getD 1 * (r y).getD 1)
  inv : ∀ x, r x ≠ none → r x⁻¹ = some ((r x).getD 1)⁻¹
  conj : ∀ x y, r x ≠ none → r (y*x*y⁻¹) = r x

namespace Correct

variable {r : W → Option D} (h : Correct r)
include h

theorem mul' {x y : W} {d e : D} (hx : r x = some d) (hy : r y = some e) :
    r (x*y) = some (d*e) := by
  simpa only [hx,hy,Option.getD_some] using h.mul x y (by simp [hx]) (by simp [hy])

theorem inv' {x : W} {d : D} (hx : r x = some d) : r x⁻¹ = some d⁻¹ := by
  simpa only [hx,Option.getD_some] using h.inv x (by simp [hx])

theorem comap {V : Type u} [Group V] (f : V →* W) : Correct (r ∘ f) where
  one := by rw [Function.comp_apply,map_one,h.one]
  mul x y hx hy := by simpa only [Function.comp_apply,map_mul] using h.mul _ _ hx hy
  inv x hx := by simpa only [Function.comp_apply,map_inv] using h.inv _ hx
  conj x y hx := by simpa only [Function.comp_apply,map_inv,map_mul] using h.conj _ (f y) hx

def graph : Subgroup (W × D) where
  carrier := {p | r p.1 = some p.2⁻¹}
  one_mem' := by simp [h.one]
  mul_mem' := by
    intro x y hx hy
    rw [Set.mem_ofPred_eq,Prod.fst_mul,Prod.snd_mul,mul_inv_rev,mul_comm y.2⁻¹]
    exact h.mul' hx hy
  inv_mem' := by
    intro x hx
    exact h.inv' hx

instance graph_normal : h.graph.Normal := by
  constructor
  intro x hx y
  change r (y.1*x.1*y.1⁻¹) = some (y.2*x.2*y.2⁻¹)⁻¹
  rw [mul_comm y.2,mul_inv_cancel_right,h.conj]
  · exact hx
  · have e : r x.1 = some x.2⁻¹ := hx
    simp [e]

abbrev Q := (W × D) ⧸ h.graph

def m : W →* h.Q := (QuotientGroup.mk' _).comp (MonoidHom.inl _ _)
def j : D →* h.Q := (QuotientGroup.mk' _).comp (MonoidHom.inr _ _)

theorem eqn (x : W) (d : D) : h.m x = h.j d ↔ r x = some d := by
  rw [←mul_inv_eq_one,←map_inv]
  change QuotientGroup.mk' h.graph (x,1) * QuotientGroup.mk' h.graph (1,d⁻¹) = 1 ↔ _
  rw [←map_mul]
  refine (QuotientGroup.eq_one_iff _).trans ?_
  change r (x * 1) = some (1 * d⁻¹)⁻¹ ↔ _
  simp

theorem faithful : Function.Injective h.j := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_bot_iff.mp
  intro d hd
  have e : h.m 1 = h.j d := (map_one _).trans (MonoidHom.mem_ker.mp hd).symm
  exact Subgroup.mem_bot.mpr (Option.some.inj (((h.eqn _ _).mp e).symm.trans h.one))

theorem central : h.j.range ≤ Subgroup.center h.Q := by
  rintro _ ⟨d,rfl⟩
  rw [Subgroup.mem_center_iff]
  intro z
  obtain ⟨⟨x,y⟩,rfl⟩ := QuotientGroup.mk'_surjective h.graph z
  let p := QuotientGroup.mk' h.graph
  change p (x,y)*p (1,d) = p (1,d)*p (x,y)
  rw [←map_mul,←map_mul]
  exact congrArg p (Prod.ext ((mul_one x).trans (one_mul x).symm) (mul_comm y d))

end Correct

variable {T : Set Law} {μ : Cardinal.{u}} {Y : Type u} {n : ℕ}

namespace Profile

variable (P : Profile T n μ Y D)

theorem raw_mem (x : F T μ Y) : P.raw x ≠ none ↔ P.mark x ∈ P.C := by
  unfold raw
  split <;> simp_all

theorem raw_correct : Correct P.raw := by
  have rd (x : F T μ Y) (hx : P.raw x ≠ none) : P.R x ((P.raw x).getD 1) := by
    apply (P.raw_iff _ _).mp
    cases h : P.raw x with
    | none => contradiction
    | some _ => rfl
  refine ⟨(P.raw_iff _ _).mpr P.R_one,?_,?_,?_⟩
  · intro x y hx hy
    exact (P.raw_iff _ _).mpr (P.R_mul (rd _ hx) (rd _ hy))
  · intro x hx
    exact (P.raw_iff _ _).mpr (P.R_inv (rd _ hx))
  · intro x y hx
    exact ((P.raw_iff _ _).mpr (P.R_conj (rd _ hx) y)).trans
      ((P.raw_iff _ _).mpr (rd _ hx)).symm

end Profile

theorem profile_of_correct (r : F T μ Y → Option D) (h : Correct r) (A : Set Y)
    (hfix : ∀ x, r (mask T μ A x / x) = some 1)
    (hL : ∀ x ∈ centralLayer (F T μ Y) n, r x ≠ none)
    (hI : ∀ (S : Finset Y) x, r x ≠ none → r (mask T μ (S : Set Y) x) ≠ none) :
    ∃ P : Profile T n μ Y D, P.A = A ∧ P.raw = r := by
  let G := h.m.range
  let C : Subgroup G := h.j.range.comap G.subtype
  have hC : C ≤ Subgroup.center G := by
    intro c hc
    rw [Subgroup.mem_center_iff]
    intro z
    exact Subtype.ext (Subgroup.mem_center_iff.mp (h.central hc) z.val)
  let i : C →* h.j.range := (G.subtype.comp C.subtype).codRestrict _ (fun c => c.property)
  let e := MulEquiv.ofBijective h.j.rangeRestrict
    ⟨fun _ _ hh => h.faithful (congrArg Subtype.val hh),h.j.rangeRestrict_surjective⟩
  let η := e.symm.toMonoidHom.comp i
  have hη : Function.Injective η := e.symm.injective.comp
    (fun _ _ hh => Subtype.ext (Subtype.ext (congrArg (fun z : h.j.range => z.val) hh)))
  let m : F T μ Y →* G := h.m.rangeRestrict
  have hm (x) : m x ∈ C ↔ r x ≠ none := by
    change (∃ d, h.j d = h.m x) ↔ _
    constructor
    · rintro ⟨d,hd⟩
      rw [(h.eqn _ _).mp hd.symm]
      simp
    · intro hx
      cases he : r x with
      | none => contradiction
      | some d => exact ⟨d,((h.eqn _ _).mpr he).symm⟩
  have hM : ∀ x, m (mask T μ A x) = m x := by
    intro x
    apply Subtype.ext
    have hx := (h.eqn _ _).mpr (hfix x)
    rw [map_one,map_div,div_eq_one] at hx
    exact hx
  let P : Profile T n μ Y D :=
    ⟨G,inferInstance,C,hC,η,hη,A,m,h.m.rangeRestrict_surjective,hM,
      fun x hx => (hm x).mpr (hL x hx),
      fun S x hx => (hm _).mpr (hI S x ((hm x).mp hx))⟩
  refine ⟨P,rfl,funext fun x => ?_⟩
  cases hr : r x with
  | none =>
    by_contra hn
    exact ((hm x).mp ((P.raw_mem x).mp hn)) hr
  | some d =>
    have hm' := (hm x).mpr (by simp [hr])
    apply (P.raw_iff _ _).mpr
    refine ⟨⟨m x,hm'⟩,rfl,?_⟩
    change e.symm (i ⟨m x,hm'⟩) = d
    apply e.injective
    rw [MulEquiv.apply_symm_apply]
    exact Subtype.ext ((h.eqn x d).mpr hr)

#print axioms profile_of_correct
end InvariantsUniversality.Deletion.EquationalGroups.Blocks
end

