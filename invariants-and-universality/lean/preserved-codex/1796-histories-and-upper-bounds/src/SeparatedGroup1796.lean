import Representatives1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (D : GroupCode M) {d f A : M.obj}

structure Separation (E : GroupCode M) (d f : M.obj) : Prop where
  reps : Representatives D d f E.carrier
  hom : Hom D E f
  inv : ∀ x, M.mem x D.carrier → M.app f (D.inverse x) = E.inverse (M.app f x)

theorem separated_group (g : PreGauge D d) : ∃ E : GroupCode M, ∃ f, Separation D E d f := by
  obtain ⟨f,A,h⟩ := representatives D g
  obtain ⟨T,t,m⟩ := D.binary
  obtain ⟨P,p⟩ := M.cartesian A A
  have sub : M.sub P T := by
    intro z hz
    obtain ⟨x,y,hx,hy,rfl⟩ := (p _).mp hz
    exact prod_hit t (h.sub _ hx) (h.sub _ hy)
  obtain ⟨b,mb,bv⟩ := post m h.map
  obtain ⟨c,mc,cv⟩ := post D.unary h.map
  obtain ⟨r,mr,rv⟩ := restrict_graph mb sub (T := A) (fun _ e => (mb.2 _ (sub _ e)).1)
  obtain ⟨i,mi,iv⟩ := restrict_graph mc h.sub (T := A) (fun _ e => (mc.2 _ (h.sub _ e)).1)
  have mul {x y} (hx : M.mem x D.carrier) (hy : M.mem y D.carrier) :
      M.productAt r (M.app f x) (M.app f y) = M.app f (D.prod x y) := by
    have q := prod_hit p (h.map.2 _ hx).1 (h.map.2 _ hy).1
    exact (rv _ q).trans ((bv _ (sub _ q)).trans (h.mul D g hx hy).symm)
  have inv {x} (hx : M.mem x D.carrier) : M.app i (M.app f x) = M.app f (D.inverse x) := by
    have q := (h.map.2 _ hx).1
    exact (iv _ q).trans ((cv _ (h.sub _ q)).trans (h.inv D g hx).symm)
  have onto (x) (hx : M.mem x A) : ∃ y, M.mem y D.carrier ∧ M.app f y = x :=
    ⟨x,h.sub _ hx,h.fixed _ hx⟩
  refine ⟨⟨A,r,M.app f D.id,i,(h.map.2 _ D.unit_mem).1,⟨P,p,mr⟩,mi,?_,?_,?_⟩,f,h,
    ⟨h.map,rfl,fun _ _ hx hy => (mul hx hy).symm⟩,fun _ hx => (inv hx).symm⟩
  · intro x y z hx hy hz
    obtain ⟨u,hu,rfl⟩ := onto _ hx
    obtain ⟨v,hv,rfl⟩ := onto _ hy
    obtain ⟨w,hw,rfl⟩ := onto _ hz
    rw [mul hu hv,mul hv hw,mul (product_mem D hu hv) hw,mul hu (product_mem D hv hw),assoc D hu hv hw]
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := onto _ hx
    rw [mul D.unit_mem hu,mul hu D.unit_mem]
    exact ⟨congrArg (M.app f) (D.unit_law _ hu).1,congrArg (M.app f) (D.unit_law _ hu).2⟩
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := onto _ hx
    rw [inv hu,mul (inverse_mem D hu) hu,mul hu (inverse_mem D hu)]
    exact ⟨congrArg (M.app f) (D.inv_law _ hu).1,congrArg (M.app f) (D.inv_law _ hu).2⟩

variable (E : GroupCode M)

theorem Separation.turn (h : Separation D E d f) {x y} (hx : M.mem x D.carrier)
    (hy : M.mem y D.carrier) :
    M.app f (Ground.turn D x y) = Ground.turn E (M.app f x) (M.app f y) := by
  unfold Ground.turn
  rw [h.hom.2.2 _ _ (product_mem D (inverse_mem D hx) hy) hx,
    h.hom.2.2 _ _ (inverse_mem D hx) hy,h.inv _ hx]

theorem Separation.onto (h : Separation D E d f) : M.Onto f D.carrier E.carrier :=
  fun x hx => ⟨x,h.reps.sub _ hx,h.reps.fixed _ hx⟩

end IU1796.History
