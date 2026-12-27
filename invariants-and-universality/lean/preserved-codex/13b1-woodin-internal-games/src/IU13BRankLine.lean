import IU13BRankNonreduction

/-! Apply the same internal obstruction to the ordinary line and its
subspaces. The agreement hypothesis here is on the actual target, with
its given topology. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {F d W P t b a e s n i j k x y f g h u v α β γ : M.obj}
variable {A B C D E H I J K L R S T U V X Y Z : M.obj}
open IU13B.ModelBT.Line.Intervals
variable {r c : M.obj}
variable {line : Line M}

theorem order_separate (l : line.Valid) (top : ∀ U, M.mem U r ↔ line.Open U)
    (q : line.lt x y) :
    ∃ U V, M.mem U r ∧ M.mem V r ∧ M.mem x U ∧ M.mem y V ∧ Miss M U V := by
  obtain ⟨a,b⟩ := less l q
  obtain ⟨⟨i,m,k⟩,_⟩ := Line.neighbors l a
  obtain ⟨_,⟨j,n,p⟩⟩ := Line.neighbors l b
  by_cases h : ∃ z, line.lt x z ∧ line.lt z y
  · obtain ⟨z,t,u⟩ := h
    have v := (less l t).2
    obtain ⟨U,d,g⟩ := int_open l top m v
    obtain ⟨V,e,w⟩ := int_open l top v n
    refine ⟨U,V,d,e,(g _).mpr ⟨a,k,t⟩,(w _).mpr ⟨b,u,p⟩,?_⟩
    intro z h f
    exact not_back l ((g _).mp h).2.2 (.inr ((w _).mp f).2.1)
  · obtain ⟨U,d,g⟩ := int_open l top m b
    obtain ⟨V,e,w⟩ := int_open l top a n
    refine ⟨U,V,d,e,(g _).mpr ⟨a,k,q⟩,(w _).mpr ⟨b,q,p⟩,?_⟩
    intro z t u
    exact h ⟨z,((w _).mp u).2.1,((g _).mp t).2.2⟩

theorem line_hausdorff (l : line.Valid) (top : ∀ U, M.mem U r ↔ line.Open U) :
    Hausdorff M line.X r := by
  intro x y hx hy ne
  rcases l.total x y hx hy with h|h|h
  · exact (ne h).elim
  · exact order_separate l top h
  · obtain ⟨U,V,u,v,a,b,k⟩ := order_separate l top h
    exact ⟨V,U,v,u,b,a,fun _ g j => k _ j g⟩

theorem restrict_space (h : Hausdorff M X r) (a : M.sub I X) (s : Subspace M I r Z) :
    Hausdorff M I Z := by
  intro x y hx hy ne
  obtain ⟨U,V,u,v,p,q,k⟩ := h _ _ (a _ hx) (a _ hy) ne
  obtain ⟨J,b,w⟩ := sub_part s u
  obtain ⟨K,c,e⟩ := sub_part s v
  exact ⟨J,K,b,c,(w _).mpr ⟨hx,p⟩,(e _).mpr ⟨hy,q⟩,
    fun _ i j => k _ ((w _).mp i).2 ((e _).mp j).2⟩

theorem interval_both (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (wf : WF M F d W) (top : ∀ U, M.mem U t ↔ CantorOpen M U)
    (l : line.Valid) (rt : ∀ U, M.mem U r ↔ line.Open U)
    (seg : Segment M line.X line.order a e I) (sub : Subspace M I r Z)
    (C : Generated M I Z c) (z : M.Product I I P) (comp : complement M P A D)
    (s : Sections M I c A) (tests : Tests M I Z c A)
    (agree : Agreement M I Z) :
    ¬pairReduction M t I Z W A ∧ ¬pairReduction M t I Z W D :=
  both w m inj wf top (restrict_space (line_hausdorff l rt)
    (fun _ h => ((seg _).mp h).1) sub) C z comp s tests agree

theorem line_both (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (wf : WF M F d W) (top : ∀ U, M.mem U t ↔ CantorOpen M U)
    (l : line.Valid) (rt : ∀ U, M.mem U r ↔ line.Open U)
    (C : Generated M line.X r c) (z : M.Product line.X line.X P)
    (comp : complement M P A D) (s : Sections M line.X c A) (tests : Tests M line.X r c A)
    (agree : Agreement M line.X r) :
    ¬pairReduction M t line.X r W A ∧ ¬pairReduction M t line.X r W D :=
  both w m inj wf top (line_hausdorff l rt) C z comp s tests agree

end IU13B.ModelBT.Wadge.Rank
