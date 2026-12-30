import B2InsideProduct
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

variable {I : V.obj → Prop} {p U W F Z G i j : V.obj}
variable {P Q : (Nat → V.obj) → Prop} {R : (Nat → V.obj) → V.obj → Prop}

theorem SharpActualInnerZF.finiteDomain (h : SharpActualInnerZF V I) (u : I U)
    {n : V.obj} (hn : V.mem n V.omega) (m : V.Map f n U) : I f := by
  obtain ⟨D,d,r⟩ := h.envelope h.actual_omega.1 u
  obtain ⟨K,_,q⟩ := h.power D d
  have prop : ∀ j, V.mem j V.omega → ∀ F, V.Map F j U → V.mem F K := by
    apply V.induct (push U (V.env K)) (fun s => ∀ F, V.Map F (s 0) (s 1) → V.mem F (s 2))
      (by sets16410)
    · intro F b
      have eq : F = V.empty := by
        apply V.laws.ext
        intro x
        exact ⟨fun z => by
          obtain ⟨i,t,_⟩ := b.1 _ z
          exact (V.laws.empty_spec i t).elim,fun z => (V.laws.empty_spec x z).elim⟩
      rw [eq]
      exact (q _).mpr ⟨h.zero,fun x l => (V.laws.empty_spec _ l).elim⟩
    intro i oi ih F b
    have l (x) (xi : V.mem x i) : V.mem x (V.succ i) := (V.mem_succ _ _).mpr (.inl xi)
    have k : V.mem i (V.succ i) := (V.mem_succ _ _).mpr (.inr rfl)
    obtain ⟨R,p₀⟩ := V.relate i U (V.env F) (fun s => V.atPair (s 2) (s 0) (s 1)) (by int16410)
    change V.Rel i U R (V.atPair F) at p₀
    obtain ⟨w,e⟩ := p₀.map (fun j a =>
      ⟨_,(b.2 _ (l j a)).1,(b.2 _ (l j a)).2,fun _ _ b' => (map_at b b').symm⟩)
    obtain ⟨R₀,nr,rel⟩ := h.addOne ((q R).mp (ih R w)).1
      (h.ordered (h.transitive _ _ h.actual_omega.1 oi) (h.transitive _ _ u (b.2 _ k).1))
    have eq : F = R₀ := by
      apply V.laws.ext
      intro x
      rw [rel]
      constructor
      · intro a
        obtain ⟨j,mj,rfl⟩ := b.1 _ a
        rcases (V.mem_succ _ _).mp mj with ji|rfl
        · exact .inl ((p₀.2 _ _ ji (b.2 _ mj).1).mpr (b.2 _ mj).2)
        exact .inr rfl
      rintro (a|rfl)
      · obtain ⟨j,c,rfl⟩ := w.1 _ a
        exact e j c
      exact (b.2 _ k).2
    apply (q _).mpr
    refine ⟨eq.symm ▸ nr,?_⟩
    intro z zF
    obtain ⟨j,a,rfl⟩ := b.1 _ zF
    exact r _ _ (V.omega_ord.1 _ (V.laws.infinity.1.2 _ oi) _ a) (b.2 _ a).1
  exact ((q f).mp (prop n hn f m)).1

end IU13B2.Dyadic.InternalTree.Loom
