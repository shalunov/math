import IU851Regular
open IU823FO IU16410 Classical
noncomputable section
namespace IU851.Join
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem to_regular {μ : M.obj} (p : BorelProb M μ) :
    Regular M (fun A => swap M (read M μ A)) := by
  refine ⟨fun _ a => encode_value (p.values _ a),by rw [p.zero,swap_zero],
    by rw [p.one,swap_one],?_,?_⟩
  · intro A B a b dis
    exact (adds_iff (p.values _ a) (p.values _ b) (p.values _ (borel_union a b))).mp
      (p.add A B a b dis)
  intro s A g i u x
  have a := p.values A (borel_join g u)
  have b (j : N M) := p.values _ (g.2 j)
  by_cases f : IU845.Frac M.omega x
  · obtain ⟨n,d,rfl,l⟩ := frac_parts f
    exact (below_swap a n d).trans ((p.cont s A g i u n d (nz l)).trans
      (exists_congr fun j => (below_swap (b j) n d).symm))
  exact iff_of_false (fun h => f ((encode_value a).1 x h))
    (fun ⟨j,h⟩ => f ((encode_value (b j)).1 x h))

theorem decode_table {μ : M.obj} {v : M.obj → M.obj} (t : Table M μ v)
    (r : Regular M v) : BorelProb M (recode M μ) := by
  have eq {A} (a : Borel M A) : read M (recode M μ) A = swap M (v A) :=
    t.retag.readout a
  have h {A} (a : Borel M A) := decode_value (r.good A a)
  refine ⟨?_,fun _ a => (eq a).symm ▸ h a,?_,?_,?_,?_⟩
  · intro z
    rw [t.retag]
    exact exists_congr fun _ => and_congr_right fun a => by rw [eq a]
  · rw [eq (borel_empty M),r.bot,swap_zero]
  · rw [eq (borel_space M),r.top,← swap_one M,involution]
  · intro A B a b d
    rw [eq a,eq b,eq (borel_union a b),adds_iff (h a) (h b) (h (borel_union a b)),
      involution,involution,involution]
    exact r.add A B a b d
  intro s A g i u n d _
  have e {B} (b : Borel M B) : Below M (read M (recode M μ) B) n d ↔
      M.mem (M.ordered n.v d.v) (v B) := by
    rw [eq b,←below_swap (h b),involution]
    rfl
  exact (e (borel_join g u)).trans ((r.cont s A g i u _).trans
    (exists_congr fun j => (e (g.2 j)).symm))

theorem prob_encode {μ : M.obj} (p : BorelProb M μ) :
    ProviderProb M (recode M μ) :=
  (Table.retag (show Table M μ (read M μ) from p.graph)).law (to_regular p)

theorem prob_decode {μ : M.obj} (p : ProviderProb M μ) :
    BorelProb M (recode M μ) :=
  decode_table (original_table p) (original_regular p)

theorem prob_roundtrip {μ : M.obj} (p : BorelProb M μ) :
    recode M (recode M μ) = μ :=
  roundtrip ((exact_graph (g:=μ) (D:=Borel M) (R:=UnitValue M)).mpr ⟨p.graph,p.values⟩)

theorem probability_transport (M : Model.{u}) (μ : M.obj) (g : Table M μ (read M μ)) :
    BorelProb M μ ↔ ProviderProb M (recode M μ) := by
  refine ⟨prob_encode,fun p => ?_⟩
  have h := prob_decode p
  rwa [roundtrip ((exact_graph (g:=μ) (D:=Borel M) (R:=fun _ => True)).mpr
    ⟨g,fun _ _ => trivial⟩)] at h

theorem null_transport {μ : M.obj} (p : BorelProb M μ) (A : M.obj) (a : Borel M A) :
    read M μ A = M.empty ↔ read M (recode M μ) A = M.empty :=
  (domain851 p A a).symm.trans ((edge845 _ _ _).trans
    ((recode_zero _ _).symm.trans (domain845 (prob_encode p) A a)))

theorem covers_transport (Y q W : M.obj) :
    Covered M (BorelProb M) Y q W ↔ Covered M (ProviderProb M) Y q W :=
  ⟨covered_mono Y q W (fun _ => domain851) (fun _ => domain845)
    (fun f p => ⟨_,prob_encode p,(recode_null f).1⟩),
   covered_mono Y q W (fun _ => domain845) (fun _ => domain851)
    (fun f p => ⟨_,prob_decode p,(recode_null f).1⟩)⟩

end IU851.Join
