import SharpActualEMCrossHull
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U W N γ i b : V.obj}

/-- An omitted ordinal whose elements belong to the closed set must
exceed omega and cannot be a successor. -/
theorem sharp_actual_em_cross_limit (cl : SharpEMMountClosure V N)
    (oh : V.sub V.omega N) (on' : V.mem V.omega N) (ob : V.Ordinal b)
    (_gb : V.mem γ b) (bn : V.sub b N) (out : ¬ V.mem b N) :
    V.mem V.omega b ∧ ¬ ∃ e, V.mem e b ∧ b = V.succ e := by
  constructor
  · rcases sharp_actual_em_receiver_compare ob V.omega_ord with eq|bo|ob'
    · exact (out (eq.symm ▸ on')).elim
    · exact (out (oh _ bo)).elim
    · exact ob'
  rintro ⟨e,eb,rfl⟩
  have en := bn _ eb
  have eq : V.succ e = V.sUnion (V.pair e (V.singleton e)) := by
    apply V.laws.ext
    intro z
    rw [V.mem_succ,V.laws.union_spec]
    constructor
    · rintro (ze|eq)
      · exact ⟨e,(V.laws.pair_spec _ _ _).mpr (.inl rfl),ze⟩
      · subst z
        exact ⟨V.singleton e,(V.laws.pair_spec _ _ _).mpr (.inr rfl),
          (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
    · rintro ⟨y,yp,zy⟩
      rcases (V.laws.pair_spec _ _ _).mp yp with rfl|rfl
      · exact .inl zy
      · exact .inr (((V.laws.pair_spec _ _ _).mp zy).elim id id)
  apply out
  rw [eq]
  exact cl.sUnion _ (cl.pair _ _ en (cl.pair _ _ en en))

/-- Foundation on the internal set of missing ordinals finds the first
gap below i, with the full initial segment already present in N. -/
theorem sharp_actual_em_cross_boundary (_h : SharpEMCrossHull V U W N)
    (cl : SharpEMMountClosure V N) (oh : V.sub V.omega N) (on' : V.mem V.omega N)
    (oi : V.Ordinal i) (gi : V.mem γ i) (gn : V.sub (V.succ γ) N) (bad : ¬ V.sub i N) :
    ∃ b, V.mem b i ∧ V.Ordinal b ∧ V.mem γ b ∧ V.mem V.omega b ∧ V.sub b N ∧
      ¬ V.mem b N ∧ (¬ ∃ e, V.mem e b ∧ b = V.succ e) := by
  obtain ⟨D,read⟩ := V.cut i (V.env N) (fun s => ¬ V.mem (s 0) (s 1)) (by int16410)
  change ∀ x, V.mem x D ↔ V.mem x i ∧ ¬ V.mem x N at read
  have ne : D ≠ V.empty := by
    intro eq
    apply bad
    exact fun x xi => Classical.byContradiction fun xn =>
      V.laws.empty_spec _ (eq ▸ (read x).mpr ⟨xi,xn⟩)
  obtain ⟨b,bd,least⟩ := V.laws.foundation D ne
  obtain ⟨bi,out⟩ := (read b).mp bd
  have ob := ord_mem oi bi
  have bn : V.sub b N := fun x xb => Classical.byContradiction fun xn =>
    least x xb ((read x).mpr ⟨oi.1 _ bi _ xb,xn⟩)
  have gb : V.mem γ b := by
    rcases oi.2.2 _ _ bi gi with eq|bg|gb
    · exact (out (gn _ ((V.mem_succ _ _).mpr (.inr eq)))).elim
    · exact (out (gn _ ((V.mem_succ _ _).mpr (.inl bg)))).elim
    · exact gb
  obtain ⟨wb,lim⟩ := sharp_actual_em_cross_limit cl oh on' ob gb bn out
  exact ⟨b,bi,ob,gb,wb,bn,out,lim⟩

end IU13B2.Dyadic.InternalTree.Loom
