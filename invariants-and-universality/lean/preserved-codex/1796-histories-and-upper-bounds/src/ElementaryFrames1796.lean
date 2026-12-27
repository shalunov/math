import FrameParameters1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {V F N W U H S r f j p : M.obj}

theorem truncate_tuple (m : M.Map j M.omega M.K) (fin : FiniteSet M S) (s : M.sub S M.omega) :
    ∃ t, M.Map t M.omega M.K ∧ FinRange M t ∧ ∀ i, M.mem i S → M.app t i = M.app j i := by
  obtain ⟨g,v,e⟩ := restrict_graph m s (T := M.K) (fun _ h => (m.2 _ (s _ h)).1)
  obtain ⟨D,h,d,a⟩ := image_finite v fin
  let x := M.app j M.empty
  have hx : M.mem x M.K := (m.2 _ M.laws.infinity.1.1).1
  obtain ⟨R,b⟩ := M.relate M.omega (M.adjoin D x) (push S (M.env g))
    (fun u => M.mem (u 0) (u 2) → M.atPair (u 3) (u 0) (u 1)) (by sets16410)
  change M.Rel M.omega (M.adjoin D x) R (fun i y => M.mem i S → M.atPair g i y) at b
  obtain ⟨t,u,q⟩ := ZFCModel.select b (fun i _ => by
    by_cases l : M.mem i S
    · exact ⟨_,(M.adjoin_iff _ _ _).mpr (.inl (a _ l)),fun _ => (v.2 _ l).2⟩
    · exact ⟨_,(M.adjoin_iff _ _ _).mpr (.inr rfl),fun k => (l k).elim⟩)
  have sub : M.sub (M.adjoin D x) M.K := fun _ w =>
    ((M.adjoin_iff _ _ _).mp w).elim (h _) (fun k => k.symm ▸ hx)
  exact ⟨t,widen u sub,⟨_,finite_insert d,u⟩,fun _ hi =>
    (map_at v (q _ (s _ hi) hi)).symm.trans (e _ hi)⟩

/-- All predicates supported on S are transferred by the *same* frame.
    No bound on the range of the original internal substitution is imposed. -/
theorem FrameModel.elementary (m : FrameModel M X V F N W U H)
    (mr : M.Map r M.K X) (nf : Naming M F N r f)
    (mj : M.Map j M.omega M.K) (fin : FiniteSet M S) (s : M.sub S M.omega) :
    ∃ p, M.mem p H ∧
      (∀ i, M.mem i S → ∀ Y, M.mem Y W →
        M.app (M.app p Y) i = M.app Y (M.app f (M.app j i))) ∧
      ∀ C, M.mem C F → Supported M V S C → (Holds M r j C ↔ TrueAt M U p C) := by
  obtain ⟨t,mt,v,eq⟩ := truncate_tuple mj fin s
  obtain ⟨b,mb,e⟩ := post mt nf.1
  obtain ⟨p,hp,a⟩ := m.pack mb fin s
  refine ⟨p,hp,?_,?_⟩
  · intro i hi Y hy
    rw [a _ hi _ hy,e _ (s _ hi),eq _ hi]
  · intro C hc c
    have w := m.witness
    have cal := w.calculus
    have d := w.truth mr nf mt v mb ((subst_iff nf.1 mt mb).mpr e) hc
    refine Iff.trans ?_ (d.trans (m.evaluate hp mb hc s c a).symm)
    obtain ⟨x,mx,u⟩ := post mj mr
    obtain ⟨y,my',l⟩ := post mt mr
    rw [holds_iff cal.semantics hc mr mj mx ((subst_iff mr mj mx).mpr u),
      holds_iff cal.semantics hc mr mt my' ((subst_iff mr mt my').mpr l)]
    apply c _ _ ((cal.space _).mpr mx) ((cal.space _).mpr my')
    intro i hi
    rw [u _ (s _ hi),l _ (s _ hi),eq _ hi]

variable (G : GroupCode M) {d t B : M.obj}

def SmallInterpretation (d : M.obj) :=
  ∃ V B F N W U H T, GroupWitness G d V B F N W U ∧ FrameModel M G.carrier V F N W U H ∧
    M.Rel H F T (TrueAt M U) ∧ M.AtMost H M.K ∧ M.AtMost N M.K ∧
    (∀ r, M.Map r M.K G.carrier → ∃ f, Naming M F N r f ∧ RowTruth G d U r f ∧
      ∀ j S, M.Map j M.omega M.K → FiniteSet M S → M.sub S M.omega →
        ∃ p, M.mem p H ∧
          (∀ i, M.mem i S → ∀ Y, M.mem Y W →
            M.app (M.app p Y) i = M.app Y (M.app f (M.app j i))) ∧
          ∀ C, M.mem C F → Supported M V S C → (Holds M r j C ↔ M.atPair T p C)) ∧
    ∀ z, M.mem z N → ∀ q : Radius M, ∃ b c : Radius M,
      Large M U (fun Y => Controls G d (M.app Y z) q b ∧ Controls G d (G.inverse (M.app Y z)) q c)

theorem small_interpretation (gch : M.GCH) (a : LeftGauge G t d) :
    SmallInterpretation G d := by
  obtain ⟨V,B,F,N,W,U,g⟩ := group_witness G gch d
  obtain ⟨H,h⟩ := frame_model g.witness g.histories.small.le g.histories.bound
  obtain ⟨T,u⟩ := h.truth_table
  refine ⟨V,B,F,N,W,U,H,T,g,h,u,h.small,g.histories.bound,?_,fun _ hz => g.both_moduli G a hz⟩
  intro r mr
  obtain ⟨f,n⟩ := g.histories.labels.name mr
  refine ⟨f,n,g.row G mr n,?_⟩
  intro j S mj b s
  obtain ⟨p,hp,e,d'⟩ := h.elementary mr n mj b s
  exact ⟨p,hp,e,fun C hc c => (d' C hc c).trans (u.2 _ _ hp hc).symm⟩

end IU1796.History
