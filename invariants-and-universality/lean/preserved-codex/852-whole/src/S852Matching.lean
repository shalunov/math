import S852Sigma
open IU16410 IU823FO IU821FO IU852FO Classical
open IU851 (UnitValue Adds BorelProb Fair C mem_cup mem_compl mem_meet mem_pre)
noncomputable section
namespace IU852FO.Sampler
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3900
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y : Γ → Real M} {i j : Γ → N M} {f g : Γ → M.obj}
local infixl:70 " ⊗ " => prod
local infixl:65 " ⊞ " => plus
variable {X Y Z T μ coin : M.obj} {a b c d e n m k : N M}

variable {s U V : M.obj}

def Match (M : Model.{u}) (coin μ s U : M.obj) :=
  IU851.Borel M U ∧ IU851.Borel M (IU851.pre M s U) ∧
  read M coin (IU851.pre M s U) = read M μ U

theorem domain (p : BorelProb M μ) (U : M.obj) :
    M.mem (M.ordered U (read M μ U)) μ ↔ IU851.Borel M U := by
  rw [p.graph]
  constructor
  · rintro ⟨a,t,e⟩
    rwa [(op_inj (M:=M) e).1]
  exact fun t => ⟨U,t,rfl⟩

theorem matchD (p : BorelProb M μ) (q : BorelProb M coin) (s : M.obj) :
    D (base M) (Match M coin μ s) := by
  let u := IU823FO.V.root M
  let a := preV s u
  let v := (IU823FO.V.const μ).rd u
  let b := (IU823FO.V.const coin).rd a
  exact (((u.ord v).mem (IU823FO.V.const _)).and
    (((a.ord b).mem (IU823FO.V.const _)).and (b.eq v))).congr
    (fun z => and_congr (domain p z) (and_congr (domain q _) Iff.rfl))

theorem diff_pre (s U V : M.obj) :
    IU851.pre M s (IU851.compl M V U) =
      IU851.compl M (IU851.pre M s V) (IU851.pre M s U) := by
  apply M.ext; intro z
  rw [mem_pre,mem_compl,mem_compl,mem_pre,mem_pre]
  exact ⟨fun p => ⟨⟨p.1,p.2.1⟩,fun h => p.2.2 h.2⟩,
    fun p => ⟨p.1.1,p.1.2,fun h => p.2 ⟨p.1.1,h⟩⟩⟩

theorem diff_match (p : BorelProb M μ) (q : BorelProb M coin) :
    Difference M (Match M coin μ s) := by
  intro A B a b l
  have u := IU851.borel_diff b.1 a.1
  have w := IU851.borel_diff b.2.1 a.2.1
  have t : M.sub (IU851.pre M s A) (IU851.pre M s B) := by
    intro z; rw [mem_pre,mem_pre]; exact fun h => ⟨h.1,l _ h.2⟩
  have f := IU851.split_add q a.2.1 b.2.1 t
  rw [a.2.2,b.2.2] at f
  unfold Match
  rw [diff_pre]
  exact ⟨u,w,cancel_right (p.values _ a.1) (q.values _ w) (p.values _ u) f
    (IU851.split_add p a.1 b.1 l)⟩

theorem match_seg (p : BorelProb M μ) (q : Fair M coin) (t : Realizes M μ s) (n k : N M) :
    Match M coin μ s (event (segment n k)) := by
  unfold Match; rw [segment_pre p t]
  exact ⟨segB n k,cut_mass q (end_unit p n k)⟩

theorem match_atom (p : BorelProb M μ) (q : Fair M coin) (t : Realizes M μ s) :
    Basic M (Match M coin μ s) := by
  intro n r
  rw [atom_diff]
  apply diff_match p q.1 _ _ (match_seg p q t _ _) (match_seg p q t _ _)
  intro z; rw [mem_event (segR _ _),mem_event (segR _ _)]
  exact fun u => ⟨u.1,trans u.2 (next _)⟩

theorem united {t : M.obj} (w : IU851.Seq M (IU851.Borel M) t)
    (u : IU851.Unites M t U) : IU851.Borel M U := by
  refine ⟨fun z a => ?_,fun D h => h.union t U ⟨w.1,fun i => (w.2 i).2 D h⟩ u⟩
  obtain ⟨i,e⟩ := (u z).mp a
  exact (w.2 i).1 z e

theorem match_limit (p : BorelProb M μ) (q : BorelProb M coin) :
    Limit M (Match M coin μ s) := by
  intro t A w l u
  have seq : IU851.Seq M (IU851.Borel M) t := ⟨w.1,fun i => (w.2 i).1⟩
  obtain ⟨g,d,e⟩ := sequence (F:=fun i => IU851.pre M s (read M t i.v))
    (preV s ((IU823FO.V.const t).rd (Num.norm (IU823FO.V.root M)).v))
  have gseq : IU851.Seq M (IU851.Borel M) g :=
    ⟨d,fun i => by rw [e]; exact (w.2 i).2.1⟩
  have inc : IU851.Increasing M g := by
    intro i j r z; rw [e,e,mem_pre,mem_pre]
    exact fun h => ⟨h.1,l i j r _ h.2⟩
  have all : IU851.Unites M g (IU851.pre M s A) := by
    intro z; rw [mem_pre,u]
    constructor
    · rintro ⟨b,i,k⟩
      exact ⟨i,by rw [e,mem_pre]; exact ⟨b,k⟩⟩
    rintro ⟨i,b⟩; rw [e,mem_pre] at b; exact ⟨b.1,i,b.2⟩
  have a := united seq u
  have b := united gseq all
  refine ⟨a,b,exact_cut (q.values _ b) (p.values _ a) ?_⟩
  intro i j nz
  rw [p.cont _ _ seq l u i j nz,q.cont _ _ gseq inc all i j nz]
  exact exists_congr fun k => by rw [e,(w.2 k).2.2]

theorem matching_system (p : BorelProb M μ) (q : Fair M coin) (t : Realizes M μ s) :
    System M (Match M coin μ s) :=
  ⟨fun _ h => h.1.1,match_atom p q t,diff_match p q.1,match_limit p q.1⟩

/-- The graph built from μ is independent of the coin graph used
for verification. Agreement holds throughout the internal sigma algebra. -/
theorem sample (p : BorelProb M μ) (q : Fair M coin) (t : Realizes M μ s) :
    Samples M coin μ s :=
  fun _ h => (gen_elim (matchD p q.1 s) (matching_system p q t) (gen_borel h)).2

theorem internal_sampler (M : Model.{u}) (μ coin : M.obj)
    (p : BorelProb M μ) (q : Fair M coin) :
    ∃ s : M.obj, IU851.Into M (C M) (C M) s ∧ Samples M coin μ s := by
  obtain ⟨s,h⟩ := graph M μ
  exact ⟨s,h.1,sample p q h⟩
end IU852FO.Sampler
