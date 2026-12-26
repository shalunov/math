import IU851Compare
open IU823FO IU16410 Classical
noncomputable section
namespace IU851.Join
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1900000
set_option maxRecDepth 3500

theorem subomega (n : N M) : M.sub n.v M.omega := by
  apply D.ind (r:=fun i => M.sub i.v M.omega) _ (empty_sub _) _ n
  · unfold Sets.sub
    fo
  intro i h x u
  exact ((succ845 i.v x).mp u).elim (h x) (fun e => e.symm ▸ i.ok)

theorem cylinder (n : N M) (r A : M.obj) :
    IU845.Cylinder (C M) n.v r A ↔ Cylinder M n r A := by
  apply forall_congr'
  intro x
  apply iff_congr Iff.rfl _
  apply and_congr_right
  intro _
  exact ⟨fun h i hi => (h _ hi).symm,fun h i hi => (h ⟨i,subomega n i hi⟩ hi).symm⟩

theorem seq_map (D f : M.obj) :
    IU845.MapOn M.omega D f ↔ Seq M (fun A => M.mem A D) f := by
  rw [maps]
  exact ⟨fun h => ⟨h.1,fun i => h.2 _ i.ok⟩,fun h => ⟨h.1,fun i t => h.2 ⟨i,t⟩⟩⟩

theorem unites {D f : M.obj} (g : IU845.MapOn M.omega D f) (B : M.obj) :
    (∀ x, M.mem x B ↔ ∃ i A, IU845.At f i A ∧ M.mem x A) ↔ Unites M f B := by
  apply forall_congr'
  intro x
  apply iff_congr Iff.rfl _
  constructor
  · rintro ⟨i,A,a,b⟩
    have e := typed g a
    exact ⟨⟨i,e.1⟩,e.2.2.symm ▸ b⟩
  · rintro ⟨i,b⟩
    exact ⟨_,_,at_read g i.ok,b⟩

theorem sigma (D : M.obj) : CylSigma M D ↔ IU845.Sigma M.omega (C M) D ∧
    ∀ n r B, M.mem n M.omega → M.mem r (C M) → IU845.Cylinder (C M) n r B → M.mem B D := by
  constructor
  · intro h
    refine ⟨⟨fun A a => (M.power_spec _ _).mp (h.typed A a),
      (borel_space M).2 D h,?_,?_⟩,?_⟩
    · intro A B a b
      have e := M.ext B (compl M (C M) A) fun x => (b x).trans (mem_compl _ _ _).symm
      exact e.symm ▸ h.neg A a
    · intro f B g u
      exact h.union f B ((seq_map _ _).mp g) ((unites g B).mp u)
    intro n r B hn _ b
    let i : N M := ⟨n,hn⟩
    have t := (cylinder i r B).mp b
    refine h.basic i (meet M r n) B (fun x u => ((mem_meet r n x).mp u).2) ?_
    intro x
    apply (t x).trans
    apply and_congr_right
    intro _
    apply forall_congr'
    intro j
    apply imp_congr_right
    intro k
    rw [mem_meet,and_iff_left (show M.mem j.v n from k)]
  · rintro ⟨d,g⟩
    refine ⟨fun A a => (M.power_spec _ _).mpr (d.1 A a),?_,?_,?_⟩
    · intro n r B hn b
      exact g _ _ _ n.ok ((M.power_spec _ _).mpr (fun x u => subomega n x (hn x u)))
        ((cylinder _ _ _).mpr b)
    · exact fun A a => d.2.2.1 A _ a (mem_compl _ _)
    · intro f B s u
      have h := (seq_map D f).mpr s
      exact d.2.2.2 f B h ((unites h _).mpr u)

theorem borel (A : M.obj) : IU845.Borel M.omega (C M) A ↔ Borel M A := by
  constructor
  · exact fun h => ⟨h.1,fun D d => h.2 D ((sigma _).mp d).1 ((sigma _).mp d).2⟩
  · exact fun h => ⟨h.1,fun D d g => h.2 D ((sigma _).mpr ⟨d,g⟩)⟩

theorem zero_event (coin : M.obj) {B : M.obj} (p : BorelProb M coin) (b : Borel M B) :
    IU845.At coin B M.empty ↔ read M coin B = M.empty := by
  rw [edge845]
  constructor
  · intro u
    obtain ⟨A,_,e⟩ := (p.graph _).mp u
    obtain ⟨rfl,h⟩ := op_inj (M:=M) e
    exact h.symm
  · exact fun h => (p.graph _).mpr ⟨B,b,congrArg (M.ordered B) h.symm⟩

/-- No condition on the tested relation beyond its two carriers. -/
theorem sections (Y W coin : M.obj) (p : BorelProb M coin) :
    IU845.Commutes M.omega (C M) coin M.empty Y W ↔
      ∀ H, Rel M Y H → Often M W fun y =>
        AEEqual M coin (hit M Y W H) (col M H y) := by
  have e (H y r : M.obj) (rc : M.mem r (C M)) :
      (IU845.At H r y ↔ IU845.InRows Y W H r) ↔
      (M.mem r (hit M Y W H) ↔ M.mem r (col M H y)) := by
    rw [edge845,rows,mem_hit,mem_col,and_iff_right rc,and_iff_right rc]
    exact iff_comm
  constructor
  · intro u H d
    obtain ⟨G,g,t⟩ := u H ((relations Y H).mpr d)
    refine ⟨G,g,fun y a => ?_⟩
    obtain ⟨B,b,z,n⟩ := t y a
    have b' := (borel _).mp b
    exact ⟨B,b',(zero_event _ p b').mp z,fun r rc k => (e H y r rc).mp
      (Classical.byContradiction fun j => k (n _ rc j))⟩
  · intro u H d
    obtain ⟨G,g,t⟩ := u H ((relations Y H).mp d)
    refine ⟨G,g,fun y a => ?_⟩
    obtain ⟨B,b,z,n⟩ := t y a
    exact ⟨B,(borel _).mpr b,(zero_event _ p b).mpr z,fun r rc k =>
      Classical.byContradiction fun j => k ((e H y r rc).mpr (n _ rc j))⟩

end IU851.Join
