import ZeroClasses16410
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 40000000
set_option maxRecDepth 15000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {G H : GroupCode M}
variable {Q d e u v w x y z : M.obj}

structure ZeroProjection (G H : GroupCode M) (d f : M.obj) : Prop where
  hom : Hom G H f
  part : ∀ x, M.mem x H.carrier ↔ M.mem x G.carrier ∧ M.app f x = x
  reps : SectionZero G d f

theorem separate_group (D : MetricCuts G d) :
    ∃ H : GroupCode M, ∃ f, ZeroProjection G H d f := by
  obtain ⟨f,S⟩ := section_zero D
  obtain ⟨A,R⟩ := M.cut G.carrier (M.env f) (fun s => M.atPair (s 1) (s 0) (s 0)) (by sets16410)
  change ∀ x, M.mem x A ↔ M.mem x G.carrier ∧ M.atPair f x x at R
  have eq (x) : M.mem x A ↔ M.mem x G.carrier ∧ M.app f x = x :=
    (R _).trans ⟨fun ⟨hx,h⟩ => ⟨hx,map_at S.map h⟩,fun ⟨hx,h⟩ => ⟨hx,by have c := (S.map.2 _ hx).2; rw [h] at c; exact c⟩⟩
  have sub {x} (h : M.mem x A) := ((eq _).mp h).1
  have fix {x} (h : M.mem x A) := ((eq _).mp h).2
  have out {x} (hx : M.mem x G.carrier) := (eq _).mpr ⟨(S.map.2 _ hx).1,S.inout hx⟩
  obtain ⟨B,b⟩ := M.cartesian A A
  obtain ⟨r,p⟩ := M.relate B A (push G.mul (M.env f))
    (fun s => ∃ z, M.atPair (s 2) (s 0) z ∧ M.atPair (s 3) z (s 1)) (by sets16410)
  change M.Rel B A r (fun t x => ∃ z, M.atPair G.mul t z ∧ M.atPair f z x) at p
  obtain ⟨B',b',mul⟩ := G.binary
  have pair {x y} (hx : M.mem x A) (hy : M.mem y A) :=
    (b' _).mpr ⟨_,_,sub hx,sub hy,rfl⟩
  obtain ⟨m,J,j⟩ := select p (fun t ht => by
    obtain ⟨_,_,hx,hy,rfl⟩ := (b _).mp ht
    have z := mul.2 _ (pair hx hy)
    exact ⟨_,out z.1,_,z.2,(S.map.2 _ z.1).2⟩)
  have op {x y} (hx : M.mem x A) (hy : M.mem y A) :
      M.productAt m x y = M.app f (G.prod x y) := by
    obtain ⟨_,a,b⟩ := j _ ((b _).mpr ⟨_,_,hx,hy,rfl⟩)
    exact (map_at S.map b).symm.trans (congrArg (M.app f) (map_at mul a).symm)
  have mp {x y} (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) :
      M.productAt m (M.app f x) (M.app f y) = M.app f (G.prod x y) :=
    (op (out hx) (out hy)).trans (S.prod D hx hy)
  obtain ⟨l,q⟩ := M.relate A A (push G.inv (M.env f))
    (fun s => ∃ z, M.atPair (s 2) (s 0) z ∧ M.atPair (s 3) z (s 1)) (by sets16410)
  change M.Rel A A l (fun t x => ∃ z, M.atPair G.inv t z ∧ M.atPair f z x) at q
  obtain ⟨i,I,k⟩ := select q (fun x hx => by
    have z := G.unary.2 _ (sub hx)
    exact ⟨_,out z.1,_,z.2,(S.map.2 _ z.1).2⟩)
  have ip {x} (hx : M.mem x A) : M.app i x = M.app f (G.inverse x) := by
    obtain ⟨_,a,b⟩ := k _ hx
    exact (map_at S.map b).symm.trans (congrArg (M.app f) (map_at G.unary a).symm)
  refine ⟨⟨A,m,M.app f G.id,i,out G.unit_mem,⟨B,b,J⟩,I,?_,?_,?_⟩,f,
    ⟨⟨⟨S.map.1,fun _ hx => ⟨out hx,(S.map.2 _ hx).2⟩⟩,rfl,fun _ _ hx hy => (mp hx hy).symm⟩,eq,S⟩⟩
  · intro x y z hx hy hz
    have a := sub hx
    have c := sub hy
    have e := sub hz
    have left := mp (product_mem G a c) e
    have right := mp a (product_mem G c e)
    rw [fix hz] at left
    rw [fix hx] at right
    rw [op hx hy,op hy hz,left,right]
    exact congrArg (M.app f) (G.assoc _ _ _ a c e)
  · intro x hx
    have a := sub hx
    have left := mp G.unit_mem a
    have right := mp a G.unit_mem
    rw [fix hx] at left right
    exact ⟨left.trans ((congrArg (M.app f) (G.unit_law _ a).1).trans (fix hx)),
      right.trans ((congrArg (M.app f) (G.unit_law _ a).2).trans (fix hx))⟩
  intro x hx
  have a := sub hx
  have c := (G.unary.2 _ a).1
  have left := mp c a
  have right := mp a c
  rw [fix hx] at left right
  unfold GroupCode.inverse at ip
  rw [ip hx]
  exact ⟨left.trans (congrArg (M.app f) (G.inv_law _ a).1),
    right.trans (congrArg (M.app f) (G.inv_law _ a).2)⟩

end IU16410.DouchaMixed
