import IU13BRankEqual

/-! The two uses of the printed graph-test hypotheses. The equalizer
with a constant handles a vertical section, and the equalizer with a
composite handles each continuous graph. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {F d W P t b a e s n i j k x y f g h u v α β γ : M.obj}
variable {A B C D E H I J K L R S T U V X Y Z : M.obj}
open IU13B.ModelBT.Line.Intervals
variable {r c : M.obj}

def matchesAt (M : ZFCModel.{u}) (W A u v : M.obj) :=
  ∀ x, real M x → (M.mem x W ↔ M.atPair A (M.app u x) (M.app v x))

def pairReduction (M : ZFCModel.{u}) (t X r W A : M.obj) :=
  ∃ u v, Cont M (M.power M.omega) t X r u ∧ Cont M (M.power M.omega) t X r v ∧
    matchesAt M W A u v

theorem section_event (top : ∀ U, M.mem U t ↔ CantorOpen M U)
    (B : Generated M (M.power M.omega) t b) (space : Hausdorff M X r)
    (C : Generated M X r c) (sections : Sections M X c A)
    (p : Cont M (M.power M.omega) t X r u) (q : Cont M (M.power M.omega) t X r v)
    (eq : matchesAt M W A u v) (hy : M.mem y X) :
    ∃ S, M.mem S b ∧ M.sub S W ∧ ∀ x, real M x → M.mem x W → M.app u x = y → M.mem x S := by
  obtain ⟨T,hT,k⟩ := sections _ hy
  obtain ⟨D,d,z⟩ := Line.Intervals.pull B C q hT
  obtain ⟨g,m,l⟩ := constant_map top r hy
  obtain ⟨E,e,j⟩ := equal_event top B space p m
  obtain ⟨S,h,w⟩ := event_meet B.sigma e d
  refine ⟨S,h,?_,?_⟩
  · intro x a
    obtain ⟨α,β⟩ := (w _).mp a
    obtain ⟨hx,f⟩ := (j _).mp α
    apply (eq _ hx).mpr
    rw [f,l _ hx]
    exact ((k _).mp ((z _).mp β).2).2
  · intro x hx a r
    apply (w _).mpr
    refine ⟨(j _).mpr ⟨hx,r.trans (l _ hx).symm⟩,(z _).mpr ⟨hx,?_⟩⟩
    apply (k _).mpr
    exact ⟨(q.1.2 _ hx).1,r ▸ (eq x hx).mp a⟩

theorem graph_event (top : ∀ U, M.mem U t ↔ CantorOpen M U)
    (B : Generated M (M.power M.omega) t b) (space : Hausdorff M X r)
    (C : Generated M X r c) (tests : Tests M X r c A)
    (p : Cont M (M.power M.omega) t X r u) (q : Cont M (M.power M.omega) t X r v)
    (eq : matchesAt M W A u v) (cont : Continuous M X r g) :
    ∃ S, M.mem S b ∧ M.sub S W ∧ ∀ x, real M x → M.mem x W →
      M.app v x = M.app g (M.app u x) → M.mem x S := by
  obtain ⟨T,hT,k⟩ := tests _ cont
  obtain ⟨D,d,z⟩ := Line.Intervals.pull B C p hT
  obtain ⟨f,m,l⟩ := composition p (show Cont M X r X r g from cont)
  obtain ⟨E,e,j⟩ := equal_event top B space q m
  obtain ⟨S,h,w⟩ := event_meet B.sigma e d
  refine ⟨S,h,?_,?_⟩
  · intro x a
    obtain ⟨α,β⟩ := (w _).mp a
    obtain ⟨hx,f⟩ := (j _).mp α
    apply (eq _ hx).mpr
    rw [f,l _ hx]
    exact ((k _).mp ((z _).mp β).2).2
  · intro x hx a r
    apply (w _).mpr
    refine ⟨(j _).mpr ⟨hx,r.trans (l _ hx).symm⟩,(z _).mpr ⟨hx,?_⟩⟩
    apply (k _).mpr
    exact ⟨(p.1.2 _ hx).1,r ▸ (eq x hx).mp a⟩

theorem trace_complements (C : Generated M X r c) (z : M.Product X X P)
    (comp : complement M P A D) (s : Sections M X c A) (t : Tests M X r c A) :
    Sections M X c D ∧ Tests M X r c D := by
  constructor
  · intro x hx
    obtain ⟨U,u,g⟩ := s x hx
    obtain ⟨V,v,k⟩ := C.sigma.compl _ u
    refine ⟨V,v,?_⟩
    intro y
    rw [k,g]
    apply and_congr_right
    intro hy
    exact ⟨fun a => (comp _).mpr ⟨(z _).mpr ⟨x,y,hx,hy,rfl⟩,fun e => a ⟨hy,e⟩⟩,
      fun a e => ((comp _).mp a).2 e.2⟩
  · intro g hg
    obtain ⟨U,u,w⟩ := t g hg
    obtain ⟨V,v,k⟩ := C.sigma.compl _ u
    refine ⟨V,v,?_⟩
    intro x
    rw [k,w]
    apply and_congr_right
    intro hx
    exact ⟨fun a => (comp _).mpr ⟨(z _).mpr ⟨x,_,hx,(hg.1.2 _ hx).1,rfl⟩,
      fun e => a ⟨hx,e⟩⟩,fun a e => ((comp _).mp a).2 e.2⟩

end IU13B.ModelBT.Wadge.Rank
