import IU13BRankPrinted

/-! A single ordinal norm in M, on all its well-founded trees at
once. Rootless trees are assigned zero. The same map is bounded on
every analytic subfamily and every Borel subfamily. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {F d W P t b a e s n i j k x y f g h u v α β γ : M.obj}
variable {A B C D E H I J K L R S T U V X Y Z : M.obj}
namespace Height
variable {G O Q r l p z : M.obj}

theorem singleton_event (top : ∀ U, M.mem U t ↔ CantorOpen M U)
    (B : Generated M (M.power M.omega) t b) (hx : real M x) :
    ∃ A, M.mem A b ∧ ∀ y, M.mem y A ↔ y = x := by
  obtain ⟨f,p,l⟩ := constant_map top t hx
  obtain ⟨R,q⟩ := M.relate (M.power M.omega) (M.power M.omega) (M.env x)
    (fun u => u 0 = u 1) (by int16410)
  obtain ⟨g,m,e⟩ := select q (fun y h => ⟨y,h,rfl⟩)
  change ∀ y, real M y → y = M.app g y at e
  have c : Line.Intervals.Cont M (M.power M.omega) t (M.power M.omega) t g := by
    refine ⟨m,?_⟩
    intro U u
    refine ⟨U,u,?_⟩
    intro y
    constructor
    · intro h
      have a := ((top _).mp u).1 _ h
      exact ⟨a,by rwa [← e _ a]⟩
    · rintro ⟨a,h⟩
      rwa [← e _ a] at h
  obtain ⟨A,a,k⟩ := equal_event top B (cantor_hausdorff top) c p
  refine ⟨A,a,?_⟩
  intro y
  rw [k]
  constructor
  · rintro ⟨v,h⟩
    rwa [← e _ v,l _ v] at h
  · rintro rfl
    exact ⟨hx,(e _ hx).symm.trans (l _ hx).symm⟩

def Norm (M : ZFCModel.{u}) (d W f : M.obj) :=
  M.Map f W M.omegaOne ∧ ∀ x, M.mem x W →
    (exactHeight M M.omega d x M.empty (M.app f x) ∨
      (¬present M d x M.empty ∧ M.app f x = M.empty))

theorem norm_exists (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (wf : WF M F d W) : ∃ f, Norm M d W f := by
  obtain ⟨t,top⟩ := cantor_topology M
  obtain ⟨b,B⟩ := generated M (fun _ h => ((top _).mp h).1)
  obtain ⟨R,q⟩ := M.relate W M.omegaOne (push M.omega (push d (M.env M.empty)))
    (fun u => exactHeight M (u 2) (u 3) (u 0) (u 4) (u 1) ∨
      (¬present M (u 3) (u 0) (u 4) ∧ u 1 = u 4))
    (by unfold exactHeight child
        apply ZFCModel.D.either
        · repeat first | apply dHigh | apply ZFCModel.D.graph | apply ZFCModel.D.sub |
            apply ZFCModel.D.succEq | apply ZFCModel.D.some | apply ZFCModel.D.both |
            apply ZFCModel.D.atom | apply ZFCModel.D.neg
        · unfold present
          int16410)
  change M.Rel W M.omegaOne R (fun x α => exactHeight M M.omega d x M.empty α ∨
    (¬present M d x M.empty ∧ α = M.empty)) at q
  apply select q
  intro x hx
  by_cases p : present M d x M.empty
  · obtain ⟨A,a,k⟩ := singleton_event top B ((wf _).mp hx).1
    obtain ⟨β,hβ,l⟩ := borel_bound w m inj top B a
      (fun y h => by rw [(k _).mp h]; exact ((wf _).mp hx).2.2)
    obtain ⟨α,hα,v⟩ := height_exists w m hβ p (l _ ((k _).mpr rfl))
    exact ⟨_,(first M).1.1.1 _ hβ _ hα,.inl v⟩
  · exact ⟨_,(first M).1.1.1 _ M.laws.omegaOne_spec.2.1 _ M.laws.infinity.1.1,.inr ⟨p,rfl⟩⟩

theorem Norm.value_at (h : Norm M d W f) (a : M.mem α M.omegaOne) (hx : M.mem x W)
    (u : exactHeight M M.omega d x M.empty α) : M.app f x = α := by
  rcases h.2 _ hx with k|k
  · exact k.unique (h.1.2 _ hx).1 a u
  · exact (k.1 u.1.node).elim

theorem Norm.calibration (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (wf : WF M F d W) (h : Norm M d W f) (k : family M d E H)
    (a : M.mem α M.omegaOne) : M.app f (M.app H α) = α :=
  h.value_at a (k.member m inj wf a) (root_exact w m inj k a)

end Height
end IU13B.ModelBT.Wadge.Rank
