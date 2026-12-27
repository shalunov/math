import IU13BDyProjection

/-! Borel return along the two-coordinate internal section of binary expansion. -/
namespace IU13B.ModelBT.Line.Dyad
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU13B.ModelBT.Line.Intervals IU13B.ModelBT.Wadge
universe u
variable {M : ZFCModel.{u}} {L : Line M} {a b c d p q x y i j k F J R u v I t r T B D f g : M.obj}
variable {K W A C H P Q V U E Y Z : M.obj}

theorem open_pull (hq : M.Product I I Q) (tr : ∀ A, M.mem A Z ↔ OpenSquare M Q r A)
    (b' : Generated M I r B) (hi : M.mem I r) (sq : Generated M Q Z C)
    (ct : ∀ U, M.mem U T ↔ CantorOpen M U)
    (hp : M.Product (M.power M.omega) (M.power M.omega) P)
    (m : Cont M I B (M.power M.omega) T g) (mh : M.Map H Q P)
    (read : ∀ x y, M.mem x I → M.mem y I →
      M.app H (M.ordered x y) = M.ordered (M.app g x) (M.app g y))
    (o : OpenSquare M P T W) :
    ∃ A, M.mem A C ∧ Pre M Q H W A := by
  obtain ⟨D,d,k,j'⟩ := boxes ct hp o
  obtain ⟨R,y'⟩ := M.relate D C (push Q (M.env H))
    (fun a => ∀ x, M.mem x (a 1) ↔ M.mem x (a 2) ∧ InverseAt M (a 3) x (a 0))
    (by unfold InverseAt; int16410)
  have y : M.Rel D C R (Pre M Q H) := by
    refine ⟨y'.1,fun U V mu mv => (y'.2 _ _ mu mv).trans ?_⟩
    exact forall_congr' fun x => iff_congr Iff.rfl (and_congr_right fun hx => inv_iff mh hx)
  obtain ⟨F,f',q'⟩ := small_image y d
    (fun _ _ _ _ _ _ a' b'' => M.laws.ext _ _ fun x => (a' x).trans (b'' x).symm)
  obtain ⟨A,ma,w⟩ := count_union sq.sigma f' (fun _ n => ((q' _).mp n).1)
  refine ⟨A,ma,fun x => (w _).trans ?_⟩
  constructor
  · rintro ⟨G,mg,p'⟩
    obtain ⟨_,U,mu,v'⟩ := (q' _).mp mg
    exact ⟨((v' _).mp p').1,(k _ mu).1 _ ((v' _).mp p').2⟩
  · rintro ⟨mx,n⟩
    obtain ⟨A,a',p'⟩ := j' _ n
    obtain ⟨_,U,V,mu,mv,p⟩ := k _ a'
    obtain ⟨E,e,s⟩ := box_pull hq tr b' hi sq m read mu mv p
    exact ⟨E,(q' _).mpr ⟨e,A,a',s⟩,(s _).mpr ⟨mx,p'⟩⟩

theorem return_square (e : Section L I J F f g) (top : ∀ U, M.mem U t ↔ L.Open U)
    (sp : Subspace M I t r) (b' : Generated M I r B)
    (ct : ∀ U, M.mem U T ↔ CantorOpen M U)
    (hp : M.Product (M.power M.omega) (M.power M.omega) P) (hq : M.Product I I Q)
    (ha : M.sub A Q) (d : SquareInverse M (M.power M.omega) f A D)
    (b : BorelSquare M P T D) : BorelSquare M Q r A := by
  obtain ⟨Z,C,tr,sq,c⟩ := square_events M Q r
  obtain ⟨Y,E,k,h,v⟩ := square_events M P T
  obtain ⟨H,mh,read⟩ := square_map hq hp e.map
  have hi : M.mem I r := (sp _).mpr ⟨_,full_open e.exp.setup.valid top,fun _ =>
    ⟨fun n => ⟨n,((e.exp.segment _).mp n).1⟩,And.left⟩⟩
  have m := right_open e.exp top sp b' ct e.map e.right
  have u' : Cont M Q C P Y H := ⟨mh,fun _ n =>
    open_pull hq tr b' hi sq ct hp m mh read ((k _).mp n)⟩
  obtain ⟨W,mw,w⟩ := pull (self_generated sq.sigma) h u' ((v _).mpr b)
  have eq : W = A := by
    apply square_ext hq (sq.sigma.sets _ mw) ha
    intro x y mx my
    have n := (hq _).mpr ⟨x,y,mx,my,rfl⟩
    have t' := d _ _ (e.map.2 _ mx).1 (e.map.2 _ my).1
    rw [e.right _ mx,e.right _ my] at t'
    exact (w _).trans ((and_iff_right n).trans (by rw [read _ _ mx my]; exact t'))
  exact eq ▸ (c _).mp mw

end IU13B.ModelBT.Line.Dyad
