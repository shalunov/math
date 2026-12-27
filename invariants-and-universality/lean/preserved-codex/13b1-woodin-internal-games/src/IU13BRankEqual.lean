import IU13BRankAgreement

/-! Equality loci for maps from Cantor space into an internal Hausdorff
space. These are tested through actual inverse images of open sets. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {F d W P t b a e s n i j k x y f g h u v α β γ : M.obj}
variable {A B C D E H I J K L R S T U V X Y Z : M.obj}
open IU13B.ModelBT.Line.Intervals
variable {r c : M.obj}

def Hausdorff (M : ZFCModel.{u}) (X r : M.obj) :=
  ∀ x y, M.mem x X → M.mem y X → x ≠ y →
    ∃ U V, M.mem U r ∧ M.mem V r ∧ M.mem x U ∧ M.mem y V ∧ Miss M U V

theorem cantor_hausdorff (top : ∀ U, M.mem U t ↔ CantorOpen M U) :
    Hausdorff M (M.power M.omega) t := by
  intro x y hx hy h
  obtain ⟨i,hi,u⟩ : ∃ i, M.mem i M.omega ∧ ¬(M.mem i x ↔ M.mem i y) := by
    apply Classical.byContradiction
    intro no
    exact h (real_ext hx hy (fun i hi => Classical.byContradiction fun q => no ⟨i,hi,q⟩))
  have t := M.laws.infinity.1.2 _ hi
  obtain ⟨U,m,g⟩ := cylinder top t x
  obtain ⟨V,n,p⟩ := cylinder top t y
  refine ⟨U,V,m,n,(g _).mpr ⟨hx,.self _ _ _⟩,(p _).mpr ⟨hy,.self _ _ _⟩,?_⟩
  intro z a b
  have j := (M.mem_succ i i).mpr (.inr rfl)
  exact u ((((g _).mp a).2 i j).trans (((p _).mp b).2 i j).symm)

theorem constant_map (top : ∀ U, M.mem U t ↔ CantorOpen M U) (r : M.obj) (hx : M.mem x X) :
    ∃ f, Cont M (M.power M.omega) t X r f ∧ ∀ y, real M y → M.app f y = x := by
  obtain ⟨R,q⟩ := M.relate (M.power M.omega) X (M.env x)
    (fun s => s 1 = s 2) (by int16410)
  obtain ⟨f,m,k⟩ := select q (fun _ _ => ⟨x,hx,rfl⟩)
  change ∀ y, real M y → M.app f y = x at k
  refine ⟨f,⟨m,?_⟩,k⟩
  intro V _
  obtain ⟨U,h⟩ := pre_set m V
  refine ⟨U,(top _).mpr ⟨fun _ e => ((h _).mp e).1,?_⟩,h⟩
  intro z u
  obtain ⟨hz,a⟩ := (h _).mp u
  rw [k _ hz] at a
  exact ⟨_,M.laws.infinity.1.1,fun y hy _ => (h _).mpr ⟨hy,by rw [k _ hy]; exact a⟩⟩

theorem equal_event (top : ∀ U, M.mem U t ↔ CantorOpen M U)
    (B : Generated M (M.power M.omega) t b) (space : Hausdorff M X r)
    (p : Cont M (M.power M.omega) t X r f) (q : Cont M (M.power M.omega) t X r g) :
    ∃ A, M.mem A b ∧ ∀ x, M.mem x A ↔ real M x ∧ M.app f x = M.app g x := by
  obtain ⟨D,h⟩ := M.cut (M.power M.omega) (push f (M.env g))
    (fun s => ¬∃ y, M.atPair (s 1) (s 0) y ∧ M.atPair (s 2) (s 0) y) (by int16410)
  have e (x) : M.mem x D ↔ real M x ∧ M.app f x ≠ M.app g x := by
    rw [h]
    apply and_congr_right
    intro hx
    exact ⟨fun u a => u ⟨_,(p.1.2 _ hx).2,a.symm ▸ (q.1.2 _ hx).2⟩,
      fun u ⟨_,k,v⟩ => u ((map_at p.1 k).trans (map_at q.1 v).symm)⟩
  have j : M.mem D t := by
    refine (top _).mpr ⟨fun _ m => ((e _).mp m).1,?_⟩
    intro x a
    obtain ⟨hx,m⟩ := (e _).mp a
    obtain ⟨U,V,u,v,l,k,w⟩ := space _ _ (p.1.2 _ hx).1 (q.1.2 _ hx).1 m
    obtain ⟨C,c,d⟩ := p.2 _ u
    obtain ⟨E,g',z⟩ := q.2 _ v
    obtain ⟨i,hi,α⟩ := ((top _).mp c).2 _ ((d _).mpr ⟨hx,l⟩)
    obtain ⟨j,hj,β⟩ := ((top _).mp g').2 _ ((z _).mpr ⟨hx,k⟩)
    obtain ⟨n,hn,s,y⟩ := two_lengths hi hj
    refine ⟨n,hn,?_⟩
    intro a ha b
    have r := ((d _).mp (α _ ha (fun _ h => b _ (s _ h)))).2
    have t := ((z _).mp (β _ ha (fun _ h => b _ (y _ h)))).2
    exact (e _).mpr ⟨ha,fun eq => w _ r (eq.symm ▸ t)⟩
  obtain ⟨A,l,v⟩ := B.sigma.compl _ (B.opens _ j)
  refine ⟨A,l,?_⟩
  intro x
  rw [v,e]
  exact and_congr_right (fun hx =>
    ⟨fun u => Classical.byContradiction (fun k => u ⟨hx,k⟩),fun u k => k.2 u⟩)

end IU13B.ModelBT.Wadge.Rank
