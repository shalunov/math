import IU13BRankTraces

/-! Detecting an unbounded rank, §13.B.1, lines 3410–3414.
Under the printed agreement principle a continuous reduction would
produce a countable-fiber table with only countable coincidences.
All sets of indices and the selected partial graph are built in M. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {F d W P t b a e s n i j k x y f g h u v α β γ : M.obj}
variable {A B C D E H I J K L R S T U V X Y Z : M.obj}
open IU13B.ModelBT.Line.Intervals
variable {r c : M.obj}

theorem trace_bound (w : words M F) (m : M.Map d F M.omega) (c : family M d E H)
    (top : ∀ U, M.mem U t ↔ CantorOpen M U) (B : Generated M (M.power M.omega) t b)
    (wf : WF M F d W) (s : M.mem S b) (sub : M.sub S W)
    (a : M.sub A M.omegaOne) (inS : ∀ α, M.mem α A → M.mem (M.app H α) S) :
    M.AtMost A M.omega :=
  bounded w m c top B s (fun _ h => ((wf _).mp (sub _ h)).2.2) a inS

theorem nonreduction (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (wf : WF M F d W) (top : ∀ U, M.mem U t ↔ CantorOpen M U)
    (space : Hausdorff M X r) (C : Generated M X r c)
    (s : Sections M X c A) (tests : Tests M X r c A)
    (agree : Agreement M X r) : ¬ pairReduction M t X r W A := by
  rintro ⟨u,v,p,q,eq⟩
  obtain ⟨b,B⟩ := generated M (fun _ h => ((top _).mp h).1)
  obtain ⟨E,H,k⟩ := codes m
  obtain ⟨f,hf,fx⟩ := compose_map k.reals p.1
  obtain ⟨g,hg,gy⟩ := compose_map k.reals q.1
  apply no_thin agree hf hg
  · intro y hy D a l
    obtain ⟨S,hS,t,z⟩ := section_event top B space C s p q eq hy
    refine trace_bound w m k top B wf hS t a ?_
    intro α e
    have h := a _ e
    exact z _ (k.reals.2 _ h).1 (k.member m inj wf h) ((fx _ h).symm.trans (l _ e))
  · intro h o D a l
    obtain ⟨S,hS,t,z⟩ := graph_event top B space C tests p q eq o
    refine trace_bound w m k top B wf hS t a ?_
    intro α e
    have h := a _ e
    apply z _ (k.reals.2 _ h).1 (k.member m inj wf h)
    rw [← gy _ h,← fx _ h]
    exact l _ e

theorem both (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (wf : WF M F d W) (top : ∀ U, M.mem U t ↔ CantorOpen M U)
    (space : Hausdorff M X r) (C : Generated M X r c)
    (z : M.Product X X P) (comp : complement M P A D)
    (s : Sections M X c A) (tests : Tests M X r c A)
    (agree : Agreement M X r) :
    ¬pairReduction M t X r W A ∧ ¬pairReduction M t X r W D := by
  obtain ⟨s',tests'⟩ := trace_complements C z comp s tests
  exact ⟨nonreduction w m inj wf top space C s tests agree,
    nonreduction w m inj wf top space C s' tests' agree⟩

theorem cantor_both (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (wf : WF M F d W) (top : ∀ U, M.mem U t ↔ CantorOpen M U)
    (B : Generated M (M.power M.omega) t b)
    (z : M.Product (M.power M.omega) (M.power M.omega) P) (comp : complement M P A D)
    (s : Sections M (M.power M.omega) b A) (tests : Tests M (M.power M.omega) t b A)
    (agree : Agreement M (M.power M.omega) t) :
    ¬toSquare M P t W A ∧ ¬toSquare M P t W D := by
  obtain ⟨a,d⟩ := both w m inj wf top (cantor_hausdorff top) B z comp s tests agree
  exact ⟨fun h => a ((reduction_iff z top).mp h),fun h => d ((reduction_iff z top).mp h)⟩

theorem cantor_finish (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (wf : WF M F d W) (top : ∀ U, M.mem U t ↔ CantorOpen M U)
    (B : Generated M (M.power M.omega) t b)
    (z : M.Product (M.power M.omega) (M.power M.omega) P) (a : M.sub A P)
    (comp : complement M P A D) (i : complement M (M.power M.omega) W I)
    (s : Sections M (M.power M.omega) b A) (tests : Tests M (M.power M.omega) t b A)
    (agree : Agreement M (M.power M.omega) t)
    (g : determined M I A) (g' : determined M I D) :
    BorelSquare M P t A := by
  obtain ⟨l,l'⟩ := cantor_both w m inj wf top B z comp s tests agree
  exact same_model_two_games z top w m wf a comp i g g' l l'

end IU13B.ModelBT.Wadge.Rank
