import CrossReflect
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

variable {P : IU11121.Forcing.Order M.toSets} (A : Presentation P) {G : Set M.obj}

theorem graph_order : OrderOn M A.carrier A.edges := by
  refine ⟨fun x h => (A.edge _ _).mpr (IU11121.Forcing.self ((A.valid _).mp h)),?_⟩
  exact fun _ _ _ _ _ _ h k => (A.edge _ _).mpr (((A.edge _ _).mp h).trans ((A.edge _ _).mp k))

theorem to_meets (g : Generic P G) : Meets M A.carrier A.edges G := by
  refine ⟨fun p h => (A.valid _).mpr (g.valid _ h),g.nonempty,?_,?_,?_⟩
  · exact fun _ _ h _ e => g.weaker _ h _ ((A.edge _ _).mp e)
  · intro p q hp hq
    obtain ⟨r,hr,u,v⟩ := g.directed _ hp _ hq
    exact ⟨r,hr,(A.edge _ _).mpr u,(A.edge _ _).mpr v⟩
  · intro D d
    obtain ⟨p,hp,k⟩ := g.ground D
    rcases k with b|b
    · exact ⟨_,b,hp⟩
    obtain ⟨q,hq,w⟩ := d.2 p ((A.valid p).mpr (g.valid p hp))
    exact (b q ((A.edge _ _).mp w) hq).elim

theorem ground_decisions (m : Meets M A.carrier A.edges G) (D : M.obj) :
    ∃ p ∈ G, DecidesAt P (fun x => M.mem x D) p := by
  obtain ⟨B,b⟩ := M.cut A.carrier (push D (M.env A.edges))
    (fun s => M.mem (s 0) (s 1) ∨ ∀ q, M.atPair (s 2) q (s 0) → ¬M.mem q (s 1))
    (by int16410)
  have h (p) : M.mem p B ↔ M.mem p A.carrier ∧ DecidesAt P (fun x => M.mem x D) p := by
    rw [b]
    exact and_congr_right fun _ => or_congr Iff.rfl
      (forall_congr' fun q => imp_congr (A.edge _ _) Iff.rfl)
  have d : DenseOn M A.carrier A.edges B := by
    refine ⟨fun t k => ((h t).mp k).1,?_⟩
    intro p hp
    by_cases x : ∃ q, IU11121.Forcing.Refines P q p ∧ M.mem q D
    · obtain ⟨q,v,f⟩ := x
      exact ⟨_,(h q).mpr ⟨(A.valid _).mpr v.1,.inl f⟩,(A.edge _ _).mpr v⟩
    exact ⟨_,(h p).mpr ⟨hp,.inr fun q v f => x ⟨q,v,f⟩⟩,(graph_order A).refl _ hp⟩
  obtain ⟨p,hp,gp⟩ := m.meets _ d
  exact ⟨_,gp,((h _).mp hp).2⟩

theorem decide_graph (m : Meets M A.carrier A.edges G) (F : M.obj → Prop)
    (D : M.obj) (h : ∀ p, M.mem p A.carrier → (M.mem p D ↔ F p)) :
    ∃ p ∈ G, DecidesAt P F p := by
  obtain ⟨p,hp,b⟩ := ground_decisions A m D
  exact ⟨_,hp,b.imp ((h _ (m.inside _ hp)).mp)
    (fun n q k u => n _ k ((h q ((A.valid _).mpr k.1)).mpr u))⟩

end IU13B2.Dyadic.Cross
