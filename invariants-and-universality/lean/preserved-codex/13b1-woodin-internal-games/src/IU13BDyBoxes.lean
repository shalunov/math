import IU13BDyLocus

/-! Open subsets of the Cantor square admit internally countable covers by open rectangles. -/
namespace IU13B.ModelBT.Line.Dyad
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU13B.ModelBT.Line.Intervals IU13B.ModelBT.Wadge
universe u
variable {M : ZFCModel.{u}} {L : Line M} {a b c d p q x y i j k F J R u v I t r T B D f g : M.obj}
variable {K W A C H P Q V U E Y Z : M.obj}

theorem basis (ct : ∀ U, M.mem U T ↔ CantorOpen M U) :
    ∃ C, M.AtMost C M.omega ∧ M.sub C T ∧
      ∀ V x, M.mem V T → M.mem x V → ∃ U, M.mem U C ∧ M.mem x U ∧ M.sub U V := by
  obtain ⟨D,d,h⟩ := short_reals M
  obtain ⟨J,j'⟩ := M.cartesian M.omega D
  have sm := count_product j' (M.refl_bound _) d
  obtain ⟨R,r'⟩ := M.relate J T (M.env (M.power M.omega))
    (fun t => ∃ i a, t 0 = M.ordered i a ∧ ∀ y,
      M.mem y (t 1) ↔ M.mem y (t 2) ∧ same M i a y) (by unfold same; int16410)
  change M.Rel J T R (fun z U => ∃ i a, z = M.ordered i a ∧
    ∀ y, M.mem y U ↔ real M y ∧ same M i a y) at r'
  obtain ⟨C,c',e⟩ := small_image r' sm (by
    rintro _ _ _ _ _ _ ⟨i,a,rfl,m⟩ ⟨_,_,k,n⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) k
    exact M.laws.ext _ _ fun y => (m _).trans (n _).symm)
  refine ⟨C,c',fun _ n => ((e _).mp n).1,?_⟩
  intro V x mv mx
  obtain ⟨i,hi,w⟩ := ((ct _).mp mv).2 _ mx
  obtain ⟨a,_,t'⟩ := truncate hi x
  have ma := (h _).mpr ⟨i,hi,fun _ n => ((t' _).mp n).1⟩
  have j : same M i a x := fun _ n => (t' _).trans ⟨And.right,fun y => ⟨n,y⟩⟩
  obtain ⟨U,m,u'⟩ := cylinder ct hi a
  refine ⟨U,(e _).mpr ⟨m,_,(j' _).mpr ⟨i,a,hi,ma,rfl⟩,i,a,rfl,u'⟩,
    (u' _).mpr ⟨((ct _).mp mv).1 _ mx,j⟩,?_⟩
  intro y my
  obtain ⟨y',v'⟩ := (u' _).mp my
  exact w _ y' fun k n => (j _ n).symm.trans (v' _ n)

theorem boxes (ct : ∀ U, M.mem U T ↔ CantorOpen M U)
    (hp : M.Product (M.power M.omega) (M.power M.omega) P)
    (o : OpenSquare M P T W) :
    ∃ D, M.AtMost D M.omega ∧
      (∀ A, M.mem A D → M.sub A W ∧ ∃ U V, M.mem U T ∧ M.mem V T ∧ M.Product U V A) ∧
      ∀ z, M.mem z W → ∃ A, M.mem A D ∧ M.mem z A := by
  obtain ⟨C,c',t',h⟩ := basis ct
  obtain ⟨J,j'⟩ := M.cartesian C C
  obtain ⟨R,r'⟩ := M.relate J (M.power W) (M.env W)
    (fun t => ∃ U V, t 0 = M.ordered U V ∧ M.Product U V (t 1)) (by
      apply D.some
      apply D.some
      apply D.both
      · apply D.orderedEq
      · apply D.product)
  change M.Rel J (M.power W) R (fun z A => ∃ U V, z = M.ordered U V ∧ M.Product U V A) at r'
  obtain ⟨D,d,e⟩ := small_image r' (count_product j' c' c') (by
    rintro _ _ _ _ _ _ ⟨_,_,rfl,m⟩ ⟨_,_,k,n⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) k
    exact M.laws.ext _ _ fun y => (m _).trans (n _).symm)
  refine ⟨D,d,?_,?_⟩
  · intro A m
    obtain ⟨s,_,k,U,V,rfl,p'⟩ := (e _).mp m
    obtain ⟨_,_,mu,mv,i'⟩ := (j' _).mp k
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) i'
    exact ⟨(M.laws.power_spec _ _).mp s,U,V,t' _ mu,t' _ mv,p'⟩
  intro z mz
  obtain ⟨x,y,_,_,rfl⟩ := (hp _).mp (o.1 _ mz)
  obtain ⟨U,V,u',v',m,n,a'⟩ := o.2 x y mz
  obtain ⟨E,me,xe,s'⟩ := h _ _ u' m
  obtain ⟨G,mg,yg,k'⟩ := h _ _ v' n
  obtain ⟨A,w⟩ := M.cartesian E G
  refine ⟨A,(e _).mpr ⟨(M.laws.power_spec _ _).mpr ?_,_,(j' _).mpr
    ⟨_,_,me,mg,rfl⟩,_,_,rfl,w⟩,(w _).mpr ⟨x,y,xe,yg,rfl⟩⟩
  intro q mq
  obtain ⟨i,j,e',g',rfl⟩ := (w _).mp mq
  exact a' _ _ (s' _ e') (k' _ g')

end IU13B.ModelBT.Line.Dyad
