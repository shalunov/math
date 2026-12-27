import IU13BRankUnbounded

/-! §13.B.1, lines 3410–3414. For each reduction candidate, use
boundedness on its sections to choose a sequence of strictly increasing
ranks. Agreement produces a continuous graph meeting that sequence at
unbounded ranks, whereas its inverse image has a countable rank bound.
The last statement retains the two internal game obligations. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {F d W P t b a e s n i j k x y f g h u v α β γ : M.obj}
variable {A B C D E H I J K L R S T U V X Y Z : M.obj}
namespace Height
variable {G O Q r l p z : M.obj}
open IU13B.ModelBT.Line.Intervals
variable {c : M.obj}

theorem sequence.graph_bound (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (wf : WF M F d W) (top : ∀ U, M.mem U t ↔ CantorOpen M U)
    (space : Hausdorff M X r) (C : Generated M X r c) (tests : Tests M X r c A)
    (p : Cont M (M.power M.omega) t X r u) (q : Cont M (M.power M.omega) t X r v)
    (eq : matchesAt M W A u v) (z : sequence M d W X u v T G f g)
    (cont : Continuous M X r h) :
    ∃ β, M.mem β M.omegaOne ∧ ∀ α, M.mem α M.omegaOne →
      M.app g α = M.app h (M.app f α) → M.mem (M.app G α) β := by
  obtain ⟨b,B⟩ := generated M (fun _ h => ((top _).mp h).1)
  obtain ⟨S,hS,t,l⟩ := graph_event top B space C tests p q eq cont
  obtain ⟨β,hβ,k⟩ := borel_ceiling w m inj wf top B hS t
  refine ⟨β,hβ,?_⟩
  intro α a e
  rw [z.fst _ a,z.snd _ a] at e
  exact k _ _ _ (l _ (z.codes.2 _ a).1 (z.wf _ a) e) (z.index.1.2 _ a).1 (z.height _ a)

theorem ranked_nonreduction (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (wf : WF M F d W) (top : ∀ U, M.mem U t ↔ CantorOpen M U)
    (space : Hausdorff M X r) (C : Generated M X r c)
    (s : Sections M X c A) (tests : Tests M X r c A)
    (agree : Agreement M X r) : ¬ pairReduction M t X r W A := by
  rintro ⟨u,v,p,q,eq⟩
  obtain ⟨T,G,f,g,z⟩ := ranked_sequence w m inj wf top space C s p q eq
  obtain ⟨h,k,y⟩ := z.unbounded agree
  obtain ⟨β,b,l⟩ := z.graph_bound w m inj wf top space C tests p q eq k
  obtain ⟨α,a,hα,e⟩ := y _ b
  exact not_self M _ ((first M).1.1.2.1 _ b _ (l _ a e) _ hα)

theorem ranked_both (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (wf : WF M F d W) (top : ∀ U, M.mem U t ↔ CantorOpen M U)
    (space : Hausdorff M X r) (C : Generated M X r c)
    (z : M.Product X X P) (comp : complement M P A D)
    (s : Sections M X c A) (tests : Tests M X r c A)
    (agree : Agreement M X r) :
    ¬pairReduction M t X r W A ∧ ¬pairReduction M t X r W D := by
  obtain ⟨s',tests'⟩ := trace_complements C z comp s tests
  exact ⟨ranked_nonreduction w m inj wf top space C s tests agree,
    ranked_nonreduction w m inj wf top space C s' tests' agree⟩

theorem ranked_games (z : M.Product (M.power M.omega) (M.power M.omega) P)
    (top : ∀ U, M.mem U t ↔ CantorOpen M U) (B : Generated M (M.power M.omega) t b)
    (agree : Agreement M (M.power M.omega) t) :
    ∃ F d W I, words M F ∧ M.Map d F M.omega ∧ M.InjOn d F ∧ M.Onto d F M.omega ∧
      WF M F d W ∧ complement M (M.power M.omega) W I ∧
      ∀ A, M.sub A P → Sections M (M.power M.omega) b A → Tests M (M.power M.omega) t b A →
        ∃ D R S, complement M P A D ∧ coded_payoff M P I A R ∧ coded_payoff M P I D S ∧
          (¬toSquare M P t W A) ∧ (¬toSquare M P t W D) ∧
          (determined M I A → determined M I D → BorelSquare M P t A) := by
  obtain ⟨F,d,W,I,w,m,j,o,wf,i,k⟩ := square_games z top
  refine ⟨F,d,W,I,w,m,j,o,wf,i,?_⟩
  intro A a s t
  obtain ⟨D,R,S,c,u,v,l⟩ := k _ a
  obtain ⟨p,q⟩ := ranked_both w m j wf top (cantor_hausdorff top) B z c s t agree
  have b := fun h => p ((reduction_iff z top).mp h)
  have b' := fun h => q ((reduction_iff z top).mp h)
  exact ⟨D,R,S,c,u,v,b,b',fun h h' => l h h' b b'⟩

end Height
end IU13B.ModelBT.Wadge.Rank
