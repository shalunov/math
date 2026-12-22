module
public import ProjectivePencilPrime15
public import Mathlib.RingTheory.Filtration
@[expose] public section
noncomputable section
open Set IsLocalRing
namespace EAC.ResultI.Pivot15.Pencil
variable {O:Type} [CommRing O] [IsDomain O] [IsLocalRing O] [IsNoetherianRing O]

theorem powers_avoid (s q:O) (ns:s≠0) (nq:¬IsUnit q):
    ∃l:ℕ,2<l ∧ ¬q^l∣s:=by
  let I:Ideal O:=Ideal.span {q}
  have ih:I≠⊤:=fun h=>nq (Ideal.span_singleton_eq_top.mp h)
  have h:∃n:ℕ,¬q^n∣s:=by
    by_contra! all
    have mem:s∈⨅n:ℕ,I^n:=Ideal.mem_iInf.mpr (fun n=>by
      change s∈(Ideal.span {q})^n
      simpa only [Ideal.span_singleton_pow,Ideal.mem_span_singleton] using all n)
    rw [I.iInf_pow_eq_bot_of_isLocalRing ih] at mem
    exact ns mem
  obtain ⟨n,hn⟩:=h
  exact ⟨n+3,by omega,fun dv=>hn ((pow_dvd_pow q (by omega : n≤n+3)).trans dv)⟩

theorem ratio_mem {K:Type} [Field K] [Algebra O K] [IsFractionRing O K] (u v:O) (nv:v≠0):
    algebraMap O K u/algebraMap O K v∈range (algebraMap O K) ↔ v∣u:=by
  let f:=algebraMap O K
  have i:=IsFractionRing.injective O K
  have vn:f v≠0:=fun z=>nv (i (z.trans (map_zero _).symm))
  constructor
  · rintro ⟨a,eq⟩;refine ⟨a,i ?_⟩
    change f u=f (v*a);rw [map_mul,mul_comm,←(eq_div_iff vn).mp eq]
  rintro ⟨a,rfl⟩;refine ⟨a,?_⟩
  change f a=f (v*a)/f v;rw [map_mul,mul_comm,mul_div_cancel_right₀ _ vn]

/-- At a point of slow infinity on a component of fast infinity not
contained in slow infinity, there is always a genuine indeterminate
pencil of slope 1/l<1/2. No polar component through the point and no
transversality, smoothness, multiplicities or resolution are assumed. -/
theorem crossing_ratio (s q:O) (ns:s≠0) (nq:¬IsUnit q) (P:Ideal O) [P.IsPrime]
    (sp:s∈P) (qp:q∉P):
    ∃l:ℕ,2<l ∧
      let h:FractionRing O:=(algebraMap O _ q)^l/algebraMap O _ s
      h∉range (algebraMap O _) ∧ h⁻¹∉range (algebraMap O _):=by
  obtain ⟨l,hl,avoid⟩:=powers_avoid s q ns nq
  have qn:q≠0:=fun e=>qp (e ▸ P.zero_mem)
  have first:¬s∣q^l:=by
    rintro ⟨d,eq⟩;apply qp;apply Ideal.IsPrime.mem_of_pow_mem inferInstance l;rw [eq];exact P.mul_mem_right _ sp
  refine ⟨l,hl,?_,?_⟩
  · rw [←map_pow];exact (ratio_mem (K:=FractionRing O) (q^l) s ns).not.mpr first
  · rw [inv_div,←map_pow];exact (ratio_mem (K:=FractionRing O) s (q^l) (pow_ne_zero _ qn)).not.mpr avoid
end EAC.ResultI.Pivot15.Pencil
end
