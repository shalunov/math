import SharpActualEMPoint
import SharpActualEMTicketLiteralFrame
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B γ i U g a F X : V.obj} {I J P : V.obj → Prop}

/-- Read the actual literal type from an assignment at a fixed cap. -/
theorem sharp_actual_em_point_at_cap
    (og : V.Ordinal γ) (bg : V.sub B γ) (oa : V.Ordinal a)
    (level : relativeLast V (sharpMarkedDefBase V B) a U)
    (assn : sharpEMPointAssignment V B γ U i g) :
    ∃ σ, sharpEMPoint V B (V.ordered γ σ) i := by
  obtain ⟨O,canonical,_⟩ := sharp_actual_em_canonical_at oa level
  obtain ⟨W,cert,_⟩ := sharp_literal_marked_def_exists_unique V B U
  obtain ⟨T,p,syn,full,_⟩ := sharp_actual_em_ticket_literal_frame cert
  obtain ⟨σ,ty⟩ := actual_type_section V T.C T.S g
  exact ⟨σ,γ,σ,a,U,O,T.C,T.E,T.S,g,rfl,og,bg,⟨oa,canonical⟩,
    ⟨T,p,syn,full,rfl,rfl,rfl⟩,assn,ty⟩

/-- Replace only the first two entries of the given internal block.
The restriction of F to every index from two onward is unchanged. -/
theorem sharp_actual_em_point_assignment_of_block
    (bu : V.mem B U) (gu : V.mem γ U)
    (fm : V.Map F (V.succ V.omega) X)
    (values : ∀ n, V.mem n V.omega →
      V.mem (V.app F n) U ∧ V.Ordinal (V.app F n) ∧ V.mem γ (V.app F n))
    (inc : ∀ n m, V.mem n V.omega → V.mem m V.omega → V.mem n m →
      V.mem (V.app F n) (V.app F m)) :
    ∃ g, sharpEMPointAssignment V B γ U (V.app F (sharpTag V 2)) g ∧
      ∀ n, V.mem n V.omega → ¬ V.mem n (sharpTag V 2) → V.app g n = V.app F n := by
  have z1 : V.mem V.empty (sharpTag V 1) := (V.mem_succ _ _).mpr (.inr rfl)
  have z2 : V.mem V.empty (sharpTag V 2) := (V.mem_succ _ _).mpr (.inl z1)
  have o2 : V.mem (sharpTag V 1) (sharpTag V 2) := (V.mem_succ _ _).mpr (.inr rfl)
  have ne : V.empty ≠ sharpTag V 1 := fun e => IU16410.not_self V _ (e ▸ z1)
  obtain ⟨G,r⟩ := V.relate V.omega U
    (push V.empty (push (sharpTag V 1) (push (sharpTag V 2) (push B (push γ (V.env F))))))
    (fun s => (s 0 = s 2 → s 1 = s 5) ∧ (s 0 = s 3 → s 1 = s 6) ∧
      (¬ V.mem (s 0) (s 4) → V.atPair (s 7) (s 0) (s 1))) (by int16410)
  change V.Rel V.omega U G (fun n u =>
    (n = V.empty → u = B) ∧ (n = sharpTag V 1 → u = γ) ∧
      (¬ V.mem n (sharpTag V 2) → V.atPair F n u)) at r
  obtain ⟨gm,read⟩ := r.map (fun n nw => by
    by_cases nt : V.mem n (sharpTag V 2)
    · rcases (V.mem_succ _ _).mp nt with h|rfl
      · have e : n = V.empty := ((V.mem_succ _ _).mp h).resolve_left (V.laws.empty_spec n)
        subst n
        exact ⟨B,bu,⟨fun _ => rfl,fun e => (ne e).elim,fun no => (no nt).elim⟩,
          fun _ _ x => x.1 rfl⟩
      · exact ⟨γ,gu,⟨fun e => (ne e.symm).elim,fun _ => rfl,fun no => (no nt).elim⟩,
          fun _ _ x => x.2.1 rfl⟩
    · exact ⟨_,(values n nw).1,
        ⟨fun e => (nt (e.symm ▸ z2)).elim,fun e => (nt (e.symm ▸ o2)).elim,
          fun _ => (fm.2 _ ((V.mem_succ _ _).mpr (.inl nw))).2⟩,
        fun _ _ x => (map_at fm (x.2.2 nt)).symm⟩)
  have keep (n : V.obj) (nw : V.mem n V.omega) (nt : ¬ V.mem n (sharpTag V 2)) :
      V.app G n = V.app F n := (map_at fm ((read _ nw).2.2 nt)).symm
  have two := emCompiler_sharp_tag_natural V 2
  refine ⟨G,⟨gm,?_,?_,?_,?_,?_⟩,keep⟩
  · exact ((read _ V.laws.infinity.1.1).1 rfl) ▸ (gm.2 _ V.laws.infinity.1.1).2
  · have one := emCompiler_sharp_tag_natural V 1
    exact ((read _ one).2.1 rfl) ▸ (gm.2 _ one).2
  · exact (keep _ two (IU16410.not_self V _)) ▸ (gm.2 _ two).2
  · intro n u nw nt nu
    rw [← map_at gm nu,keep n nw nt]
    exact (values n nw).2
  · intro n m u v nw mw nt mt nm nu mv
    rw [← map_at gm nu,← map_at gm mv,keep n nw nt,keep m mw mt]
    exact inc n m nw mw nm

/-- The omega entry of a block of length omega plus one bounds its
entire initial assignment. The type is taken at exactly that cap. -/
theorem sharp_actual_em_point_of_block (og : V.Ordinal γ) (bg : V.sub B γ)
    (fm : V.Map F (V.succ V.omega) X)
    (ord : ∀ n, V.mem n (V.succ V.omega) → V.Ordinal (V.app F n) ∧ V.mem γ (V.app F n))
    (inc : ∀ n m, V.mem n (V.succ V.omega) → V.mem m (V.succ V.omega) →
      V.mem n m → V.mem (V.app F n) (V.app F m)) :
    ∃ σ, sharpEMPoint V B (V.ordered γ σ) (V.app F (sharpTag V 2)) := by
  have cap : V.mem V.omega (V.succ V.omega) := (V.mem_succ _ _).mpr (.inr rfl)
  have liftW (n : V.obj) (nw : V.mem n V.omega) : V.mem n (V.succ V.omega) :=
    (V.mem_succ _ _).mpr (.inl nw)
  obtain ⟨oa,ga⟩ := ord _ cap
  obtain ⟨U,level,_,bu,au,_⟩ := sharp_actual_em_history_level bg oa ga
  obtain ⟨g,assn,_⟩ := sharp_actual_em_point_assignment_of_block bu (au _ ga) fm
    (fun n nw => ⟨au _ (inc _ _ (liftW _ nw) cap nw),ord _ (liftW _ nw)⟩)
    (fun n m nw mw => inc _ _ (liftW n nw) (liftW m mw))
  exact sharp_actual_em_point_at_cap og bg oa level assn

/-- The type witness may vary with the block, even for a fixed mark.
This is an existence statement for individual points only. -/
theorem sharp_actual_em_point_of_tail (og : V.Ordinal γ) (bg : V.sub B γ)
    (tail : forcingTail V I J P γ) :
    ∃ σ i, J i ∧ sharpEMPoint V B (V.ordered γ σ) i := by
  obtain ⟨F,_,fm,h,inc⟩ := tail.blocks (V.succ V.omega) γ (sharp_em_succ_ordinal V.omega_ord) og
  obtain ⟨σ,point⟩ := sharp_actual_em_point_of_block og bg fm
    (fun _ hn => tail.ord _ (h _ hn).1) inc
  exact ⟨σ,_,(h _ ((V.mem_succ _ _).mpr (.inl (emCompiler_sharp_tag_natural V 2)))).1,point⟩

end IU13B2.Dyadic.InternalTree.Loom
