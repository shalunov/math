import IU885Representation

/-! Consequences for an arbitrary representing probability. Saturated
events have completed mass zero or one. A nonprincipal law gives each
whole class, hence every fibre after deleting a prefix, a null hull. -/
namespace InvariantsUniversality.Internal884.Q885
open ZF InvariantsUniversality.Internal884.Bind Transfer
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {Q W p ρ A B v x y n q : M}

def Nonprincipal (Q W : M) := ∀ q, q ∈ₘ Q → ¬pair q q ∈ₘ W
def InvariantEvent (A : M) := Sub A (power ωₘ) ∧
  ∀ x y, Tape x → Tape y → EZero x y → (x ∈ₘ A ↔ y ∈ₘ A)

theorem RepresentativeLaw.law (h : RepresentativeLaw Q p W ρ) :
    IU845.FiniteLaw ωₘ ρ (IU845.Borel ωₘ (power ωₘ)) := h.1.1

theorem RepresentativeLaw.read (h : RepresentativeLaw Q p W ρ) (a : Sub B Q)
    (t : IU845.Pre (power ωₘ) p B A) :
    ∃ v, IU845.Completed ωₘ (power ωₘ) ρ A v ∧
      ((B ∈ₘ W ∧ v = IU851.Join.full (model M)) ∨ (¬B ∈ₘ W ∧ v = ∅ₘ)) := by
  obtain ⟨S,v,d,e,f⟩ := h.1.2.2 B a
  have i : S = A := ZF.ext fun r => (d r).trans (t r).symm
  subst S
  exact ⟨v,e,((IU851.Join.lift_indicator (M:=model M) Q W).2 _ a _).mp f⟩

theorem QuotientProjection.pre_invariant (j : QuotientProjection Q p) (t : InvariantEvent A) :
    ∃ B, Sub B Q ∧ IU845.Pre (power ωₘ) p B A := by
  obtain ⟨B,u⟩ := separation Q (fun q => ∃ x, x ∈ₘ A ∧ edge p x q) (by iu884_formula)
  refine ⟨B,fun _ h => ((u _).mp h).1,fun r => ⟨fun a => ?_,?_⟩⟩
  · obtain ⟨q,e⟩ := j.1.2.1 _ (t.1 _ a)
    exact ⟨t.1 _ a,q,e,(u _).mpr ⟨(j.1.val e).2,r,a,e⟩⟩
  · rintro ⟨hr,q,e,z⟩
    obtain ⟨m,x,k,f⟩ := (u _).mp z
    have l := ((j.2.2 q m).2.1 _).mp e
    have i := ((j.2.1 x q).mp f).2
    exact (t.2 _ _ (power_spec.mp (t.1 _ k)) (power_spec.mp hr) ((i _).mp l).2).mp k

theorem RepresentativeLaw.tail_completed (h : RepresentativeLaw Q p W ρ)
    (j : QuotientProjection Q p) (t : InvariantEvent A) :
    IU845.Completed ωₘ (power ωₘ) ρ A ∅ₘ ∨
    IU845.Completed ωₘ (power ωₘ) ρ A (IU851.Join.full (model M)) := by
  obtain ⟨B,b,k⟩ := j.pre_invariant t
  obtain ⟨v,e,⟨_,rfl⟩|⟨_,rfl⟩⟩ := h.read b k
  · exact .inr e
  · exact .inl e

theorem RepresentativeLaw.tail_trivial (h : RepresentativeLaw Q p W ρ) (j : QuotientProjection Q p)
    (t : InvariantEvent A) (a : edge ρ A v) :
    v = ∅ₘ ∨ v = IU851.Join.full (model M) := by
  have eq {w : M} (k : IU845.Completed ωₘ (power ωₘ) ρ A w) : v = w := by
    obtain ⟨_,_,_,_,_,l,r,b,d⟩ := k
    have Z := IU851.Join.host (model M)
    have O := IU851.Join.sameOmega (model M)
    exact sub_antisymm (h.law.mono Z O a d r) (h.law.mono Z O b a l)
  exact (h.tail_completed j t).imp eq eq

theorem RepresentativeLaw.class_null (h : RepresentativeLaw Q p W ρ) (j : QuotientProjection Q p)
    (w : Nonprincipal Q W) (t : q ∈ₘ Q) : IU845.Completed ωₘ (power ωₘ) ρ q ∅ₘ := by
  have a : Sub (pair q q) Q := fun _ k => (or_self_iff.mp (pair_spec.mp k)).symm ▸ t
  have b : IU845.Pre (power ωₘ) p (pair q q) q := by
    intro r
    have v := (j.2.2 q t).2.1 r
    refine ⟨fun m => ⟨(j.1.val (v.mpr m)).1,q,v.mpr m,pair_spec.mpr (.inl rfl)⟩,?_⟩
    rintro ⟨_,y,e,k⟩
    have eq : y = q := or_self_iff.mp (pair_spec.mp k)
    subst y
    exact v.mp e
  obtain ⟨v,e,⟨l,_⟩|⟨_,rfl⟩⟩ := h.read a b
  · exact (w q t l).elim
  · exact e

theorem RepresentativeLaw.null_suffix (h : RepresentativeLaw Q p W ρ)
    (j : QuotientProjection Q p) (w : Nonprincipal Q W) (t : Tape x) (m : n ∈ₘ ωₘ) :
    ∃ B, IU845.Borel ωₘ (power ωₘ) B ∧ edge ρ B ∅ₘ ∧
      ∀ y, Tape y → Tail x y n → y ∈ₘ B := by
  obtain ⟨q,e⟩ := j.1.2.1 x (power_spec.mpr t)
  obtain ⟨_,_,B,_,b,_,r,_,v⟩ := h.class_null j w (j.1.val e).2
  exact ⟨B,b,v,fun y u g => r y ((((j.2.1 _ _).mp e).2 y).mpr ⟨u,n,m,g⟩)⟩
end InvariantsUniversality.Internal884.Q885
