import IU13BRankNode

/-! One simultaneous table of ordinal ranks, with its range contained
in one countable ordinal. Each entry equals the supremum of the
successors of the ranks of its immediate children. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {F d W P t b a e s n i j k x y f g h u v α β γ : M.obj}
variable {A B C D E H I J K L R S T U V X Y Z : M.obj}
namespace Height
variable {G O Q r l p z : M.obj}

def value (M : ZFCModel.{u}) (v x s : M.obj) := M.app v (M.ordered x s)

structure ranks (M : ZFCModel.{u}) (A d β J v : M.obj) : Prop where
  domain : ∀ z, M.mem z J ↔ ∃ x s, M.mem x A ∧ present M d x s ∧ z = M.ordered x s
  map : M.Map v J β
  equation : ∀ x s, M.mem x A → present M d x s → ∀ γ,
    M.mem γ (value M v x s) ↔ ∃ u, child M M.omega s u ∧ present M d x u ∧
      (γ = value M v x u ∨ M.mem γ (value M v x u))

theorem assign (w : words M F) (m : M.Map d F M.omega) (wf : WF M F d W)
    (a : M.sub A W) (hβ : M.mem β M.omegaOne)
    (k : ∀ x, M.mem x A → ¬high M M.omega d x M.empty β) :
    ∃ J v, ranks M A d β J v ∧
      ∀ x s, M.mem x A → present M d x s → exactHeight M M.omega d x s (value M v x s) := by
  obtain ⟨J,r⟩ := M.relate A F (M.env d)
    (fun u => present M (u 2) (u 0) (u 1)) (by unfold present; int16410)
  change M.Rel A F J (present M d) at r
  have dom (z) : M.mem z J ↔ ∃ x s, M.mem x A ∧ present M d x s ∧ z = M.ordered x s := by
    constructor
    · intro h
      obtain ⟨x,s,hx,hs,rfl⟩ := r.1 _ h
      exact ⟨x,s,hx,(r.2 _ _ hx hs).mp h,rfl⟩
    · rintro ⟨x,s,hx,hs,rfl⟩
      have u : M.mem s F := by obtain ⟨_,p,_⟩ := hs; exact (pair_domain m p).1
      exact (r.2 _ _ hx u).mpr hs
  obtain ⟨R,q⟩ := M.relate J β (push M.omega (M.env d))
    (fun u => ∃ x s, u 0 = M.ordered x s ∧ exactHeight M (u 2) (u 3) x s (u 1))
    (by unfold exactHeight child
        repeat first | apply dHigh | apply ZFCModel.D.graph | apply ZFCModel.D.sub |
          apply ZFCModel.D.succEq | apply ZFCModel.D.orderedEq | apply ZFCModel.D.some |
          apply ZFCModel.D.both | apply ZFCModel.D.atom | apply ZFCModel.D.neg)
  change M.Rel J β R (fun z ρ => ∃ x s, z = M.ordered x s ∧ exactHeight M M.omega d x s ρ) at q
  obtain ⟨v,b,t⟩ := select q (fun z hz => by
    obtain ⟨x,s,hx,hs,rfl⟩ := (dom _).mp hz
    have val := ((wf _).mp (a _ hx)).2.1
    obtain ⟨ρ,hρ,e⟩ := height_exists w m hβ hs (below_root w m val hβ (k _ hx) s)
    exact ⟨ρ,hρ,x,s,rfl,e⟩)
  have e (x s) (hx : M.mem x A) (hs : present M d x s) :
      exactHeight M M.omega d x s (value M v x s) := by
    obtain ⟨_,_,g,u⟩ := t _ ((dom _).mpr ⟨x,s,hx,hs,rfl⟩)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) g
    exact u
  have small (x s) (hx : M.mem x A) (hs : present M d x s) :
      M.mem (value M v x s) M.omegaOne :=
    (first M).1.1.1 _ hβ _ (b.2 _ ((dom _).mpr ⟨x,s,hx,hs,rfl⟩)).1
  refine ⟨J,v,⟨dom,b,?_⟩,e⟩
  intro x s hx hs γ
  have g := e _ _ hx hs
  have z := small _ _ hx hs
  constructor
  · intro i
    obtain ⟨u,r,l⟩ := g.1.next i
    exact ⟨u,r,l.node,((e _ _ hx l.node).threshold w m (small _ _ hx l.node)
      ((first M).1.1.1 _ z _ i)).mp l⟩
  · rintro ⟨u,f,h,l⟩
    have j := small _ _ hx h
    have hγ : M.mem γ M.omegaOne := l.elim (fun r => r.symm ▸ j)
      (fun r => (first M).1.1.1 _ j _ r)
    have y := ((e _ _ hx h).threshold w m j hγ).mpr l
    rcases (first M).1.1.2.2 _ _ hγ z with i|i|i
    · exact (g.2 ⟨u,f,i ▸ y⟩).elim
    · exact i
    · exact (g.2 ⟨u,f,y.lower w m hγ i⟩).elim

theorem analytic_ranks (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (wf : WF M F d W) (a : analyticSet M A) (sub : M.sub A W) :
    ∃ β J v, M.mem β M.omegaOne ∧ M.AtMost β M.omega ∧ ranks M A d β J v ∧
      ∀ x s, M.mem x A → present M d x s → exactHeight M M.omega d x s (value M v x s) := by
  obtain ⟨β,hβ,k⟩ := analytic_bound w m inj a (fun _ h => ((wf _).mp (sub _ h)).2.2)
  obtain ⟨J,v,b⟩ := assign w m wf sub hβ k
  exact ⟨β,J,v,hβ,below_one hβ,b⟩

theorem borel_ranks (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (wf : WF M F d W) (top : ∀ U, M.mem U t ↔ CantorOpen M U)
    (B : Generated M (M.power M.omega) t b) (a : M.mem A b) (sub : M.sub A W) :
    ∃ β J v, M.mem β M.omegaOne ∧ M.AtMost β M.omega ∧ ranks M A d β J v ∧
      ∀ x s, M.mem x A → present M d x s → exactHeight M M.omega d x s (value M v x s) := by
  obtain ⟨β,hβ,k⟩ := borel_bound w m inj top B a (fun _ h => ((wf _).mp (sub _ h)).2.2)
  obtain ⟨J,v,z⟩ := assign w m wf sub hβ k
  exact ⟨β,J,v,hβ,below_one hβ,z⟩

end Height
end IU13B.ModelBT.Wadge.Rank
