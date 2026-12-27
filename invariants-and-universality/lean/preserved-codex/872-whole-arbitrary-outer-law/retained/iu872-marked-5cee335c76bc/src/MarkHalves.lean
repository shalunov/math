import MatchReadback

namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
variable {a b c u v x t y t₁ t₂ y₁ y₂ R W : V}

/-- Which oracles compute an actual joined tape, including for
lengths internal to the model. -/
theorem mark_join_iff (hu : M.E u h.tape) (hv : M.E v h.tape)
    (hx : M.E x h.tape) (e : M.Flattens u v x) (y : V) :
    h.TuringLe x y ↔ h.TuringLe u y ∧ h.TuringLe v y := by
  obtain ⟨l,r⟩ := h.join_proj hu hv hx e
  exact ⟨fun t => ⟨h.turing_trans l t,h.turing_trans r t⟩,
    fun t => h.join_le hu hv hx e t.1 t.2⟩

section
variable (ha : M.E a h.tape) (hu : M.E u h.tape) (hv : M.E v h.tape)
  (hx : M.E x h.tape) (ht : M.E t h.tape) (hb : M.E b h.tape) (hc : M.E c h.tape)
  (uv : M.Flattens u v x) (ax : M.Flattens a x t)
  (au : M.Flattens a u b) (av : M.Flattens a v c)
include ha hu hv hx ht hb hc uv ax au av

/-- The two masks together have the degree of the original joined input. -/
theorem mark_halves_iff (y : V) :
    h.TuringLe t y ↔ h.TuringLe b y ∧ h.TuringLe c y := by
  rw [h.mark_join_iff ha hx ht ax, h.mark_join_iff hu hv hx uv,
    h.mark_join_iff ha hu hb au, h.mark_join_iff ha hv hc av]
  exact ⟨fun e => ⟨⟨e.1,e.2.1⟩,e.1,e.2.2⟩, fun e => ⟨e.1.1,e.1.2,e.2.2⟩⟩

/-- Both orders of freezing a complementary half keep the input degree. -/
theorem mark_halves_same (h₁ : M.E t₁ h.tape) (h₂ : M.E t₂ h.tape)
    (bv : M.Flattens b v t₁) (cu : M.Flattens c u t₂) :
    h.SameDegree t₁ t ∧ h.SameDegree t₂ t := by
  have test := h.mark_halves_iff ha hu hv hx ht hb hc uv ax au av
  obtain ⟨bt,ct⟩ := (test _).mp (h.turing_refl t)
  obtain ⟨ab,ut⟩ := h.join_proj ha hu hb au
  obtain ⟨ac,vc⟩ := h.join_proj ha hv hc av
  obtain ⟨bs,vs⟩ := h.join_proj hb hv h₁ bv
  obtain ⟨cr,ur⟩ := h.join_proj hc hu h₂ cu
  exact ⟨⟨h.join_le hb hv h₁ bv bt (h.turing_trans vc ct),
    (test _).mpr ⟨bs,h.join_le ha hv hc av (h.turing_trans ab bs) vs⟩⟩,
    ⟨h.join_le hc hu h₂ cu ct (h.turing_trans ut bt),
    (test _).mpr ⟨h.join_le ha hu hb au (h.turing_trans ac cr) ur,cr⟩⟩⟩

/-- Correct decodings in any two representatives of the same parent
class cannot coexist at a live point of the readback obstruction. -/
theorem mark_halves_block (obs : h.DiffuseMap a W R) (xy : M.App R x y)
    (one : h.SameDegree y₁ y) (two : h.SameDegree y₂ y) :
    ¬ (h.TuringLe b y₁ ∧ h.TuringLe c y₂) := by
  intro t'
  apply obs.misses x y t xy ht ax
  exact (h.mark_halves_iff ha hu hv hx ht hb hc uv ax au av y).mpr
    ⟨h.turing_trans t'.1 one.1,h.turing_trans t'.2 two.1⟩
end
end IU872.ZF.Ops.Model
