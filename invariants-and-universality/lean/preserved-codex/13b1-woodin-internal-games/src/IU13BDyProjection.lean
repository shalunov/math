import IU13BDyBoxes

/-! Internal projection maps and pullbacks of basic rectangles. -/
namespace IU13B.ModelBT.Line.Dyad
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU13B.ModelBT.Line.Intervals IU13B.ModelBT.Wadge
universe u
variable {M : ZFCModel.{u}} {L : Line M} {a b c d p q x y i j k F J R u v I t r T B D f g : M.obj}
variable {K W A C H P Q V U E Y Z : M.obj}

theorem projections (hq : M.Product I I Q) (tr : ∀ A, M.mem A Z ↔ OpenSquare M Q r A)
    (b' : Generated M I r B) (hi : M.mem I r) :
    ∃ u v, Cont M Q Z I r u ∧ Cont M Q Z I r v ∧
      ∀ x y, M.mem x I → M.mem y I → M.app u (M.ordered x y) = x ∧ M.app v (M.ordered x y) = y := by
  obtain ⟨R,w⟩ := M.relate Q I (M.env I) (fun a => ∃ y, a 0 = M.ordered (a 1) y) (by int16410)
  obtain ⟨H,e⟩ := M.relate Q I (M.env I) (fun a => ∃ x, a 0 = M.ordered x (a 1)) (by int16410)
  obtain ⟨u,m,k⟩ := select w fun z mz => by
    obtain ⟨x,y,mx,_,t'⟩ := (hq _).mp mz
    exact ⟨x,mx,y,t'⟩
  obtain ⟨v,n,j'⟩ := select e fun z mz => by
    obtain ⟨x,y,_,my,t'⟩ := (hq _).mp mz
    exact ⟨y,my,x,t'⟩
  have read (x y) (mx : M.mem x I) (my : M.mem y I) :
      M.app u (M.ordered x y) = x ∧ M.app v (M.ordered x y) = y := by
    have t' := (hq _).mpr ⟨x,y,mx,my,rfl⟩
    obtain ⟨_,a'⟩ := k _ t'
    obtain ⟨_,d'⟩ := j' _ t'
    exact ⟨(ordered_inj (M := M) a').1.symm,(ordered_inj (M := M) d').2.symm⟩
  refine ⟨u,v,⟨m,?_⟩,⟨n,?_⟩,read⟩
  · intro U mu
    have sub := b'.sigma.sets U (b'.opens _ mu)
    obtain ⟨A,p'⟩ := pre_set m U
    refine ⟨A,(tr _).mpr ⟨fun _ q' => ((p' _).mp q').1,?_⟩,p'⟩
    intro x y h'
    obtain ⟨s,d⟩ := (p' _).mp h'
    obtain ⟨mx,my⟩ := pair_mem hq (x := x) (y := y) s
    rw [(read x y mx my).1] at d
    exact ⟨U,I,mu,hi,d,my,fun a b ha hb => (p' _).mpr ⟨(hq _).mpr ⟨_,_,sub _ ha,hb,rfl⟩,
      (read a b (sub _ ha) hb).1.symm ▸ ha⟩⟩
  · intro V mv
    have sub := b'.sigma.sets V (b'.opens _ mv)
    obtain ⟨A,p'⟩ := pre_set n V
    refine ⟨A,(tr _).mpr ⟨fun _ q' => ((p' _).mp q').1,?_⟩,p'⟩
    intro x y h'
    obtain ⟨s,d⟩ := (p' _).mp h'
    obtain ⟨mx,my⟩ := pair_mem hq (x := x) (y := y) s
    rw [(read x y mx my).2] at d
    exact ⟨I,V,hi,mv,mx,d,fun a b ha hb => (p' _).mpr ⟨(hq _).mpr ⟨_,_,ha,sub _ hb,rfl⟩,
      (read a b ha (sub _ hb)).2.symm ▸ hb⟩⟩

theorem box_pull (hq : M.Product I I Q) (tr : ∀ A, M.mem A Z ↔ OpenSquare M Q r A)
    (b' : Generated M I r B) (hi : M.mem I r) (sq : Generated M Q Z C)
    (m : Cont M I B (M.power M.omega) T g)
    (read : ∀ x y, M.mem x I → M.mem y I →
      M.app H (M.ordered x y) = M.ordered (M.app g x) (M.app g y))
    (mu : M.mem U T) (mv : M.mem V T) (p' : M.Product U V A) :
    ∃ W, M.mem W C ∧ Pre M Q H A W := by
  obtain ⟨u,v,u',v',p⟩ := projections hq tr b' hi
  obtain ⟨E,e,i'⟩ := m.2 _ mu
  obtain ⟨F,f',j'⟩ := m.2 _ mv
  obtain ⟨D,d,w⟩ := pull sq b' u' e
  obtain ⟨G,t',k⟩ := pull sq b' v' f'
  obtain ⟨W,mw,y'⟩ := inter_borel sq.sigma d t'
  refine ⟨W,mw,fun z => ?_⟩
  rw [y',w,k]
  by_cases n : M.mem z Q
  · obtain ⟨x,y,mx,my,rfl⟩ := (hq _).mp n
    rw [(p _ _ mx my).1,(p _ _ mx my).2,i',j',read _ _ mx my,p']
    constructor
    · exact fun a' => ⟨n,_,_,a'.1.2.2,a'.2.2.2,rfl⟩
    · rintro ⟨_,_,_,q',r',e'⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e'
      exact ⟨⟨n,mx,q'⟩,n,my,r'⟩
  exact ⟨fun a' => (n a'.1.1).elim,fun a' => (n a'.1).elim⟩

end IU13B.ModelBT.Line.Dyad
