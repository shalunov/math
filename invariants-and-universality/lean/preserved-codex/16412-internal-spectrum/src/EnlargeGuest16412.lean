import ProductCoordinates16412

/-! The embedding into a padded group with carrier literally K.
Only the guest law and the cardinal upper bound on its carrier are used. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
universe u
namespace IU16410.Spectrum
open ZFCModel
variable {M : ZFCModel.{u}} {G H : GroupCode M} {f k d : M.obj}

theorem Coords.pad (C : Coords G H f k d) :
    ∃ B : GroupCode M, B.carrier = k ∧ ∃ j, Embedding G B j := by
  obtain ⟨D,hD⟩ := M.cartesian k k
  obtain ⟨m,hm,mul⟩ := C.multiply hD
  obtain ⟨v,hv,inv⟩ := C.invert
  let e := M.productAt f G.id H.id
  have assoc (a b c) (ha : M.mem a k) (hb : M.mem b k) (hc : M.mem c k) :
      M.productAt m (M.productAt m a b) c = M.productAt m a (M.productAt m b c) := by
    obtain ⟨x,u,hx,hu,rfl⟩ := C.decompose ha
    obtain ⟨y,w,hy,hw,rfl⟩ := C.decompose hb
    obtain ⟨z,t,hz,ht,rfl⟩ := C.decompose hc
    rw [mul _ _ _ _ hx hu hy hw,mul _ _ _ _ hy hw hz ht,
      mul _ _ _ _ (prod_mem G hx hy) (prod_mem H hu hw) hz ht,
      mul _ _ _ _ hx hu (prod_mem G hy hz) (prod_mem H hw ht)]
    unfold GroupCode.prod
    rw [G.assoc _ _ _ hx hy hz,H.assoc _ _ _ hu hw ht]
  have unit (a) (ha : M.mem a k) : M.productAt m e a = a ∧ M.productAt m a e = a := by
    obtain ⟨x,u,hx,hu,rfl⟩ := C.decompose ha
    unfold e
    rw [mul _ _ _ _ G.unit_mem H.unit_mem hx hu,mul _ _ _ _ hx hu G.unit_mem H.unit_mem]
    unfold GroupCode.prod
    rw [(G.unit_law _ hx).1,(G.unit_law _ hx).2,(H.unit_law _ hu).1,(H.unit_law _ hu).2]
    exact ⟨rfl,rfl⟩
  have inverses (a) (ha : M.mem a k) :
      M.productAt m (M.app v a) a = e ∧ M.productAt m a (M.app v a) = e := by
    obtain ⟨x,u,hx,hu,rfl⟩ := C.decompose ha
    have hxi : M.mem (G.inverse x) G.carrier := (G.unary.2 _ hx).1
    have hui : M.mem (H.inverse u) H.carrier := (H.unary.2 _ hu).1
    rw [inv _ _ hx hu,mul _ _ _ _ hxi hui hx hu,mul _ _ _ _ hx hu hxi hui]
    unfold GroupCode.prod GroupCode.inverse
    rw [(G.inv_law _ hx).1,(G.inv_law _ hx).2,(H.inv_law _ hu).1,(H.inv_law _ hu).2]
    exact ⟨rfl,rfl⟩
  let B : GroupCode M := ⟨k,m,e,v,C.bound G.unit_mem H.unit_mem,⟨D,hD,hm⟩,hv,assoc,unit,inverses⟩
  obtain ⟨r,hr⟩ := M.relate G.carrier k (push f (M.env H.id))
    (fun s => MulAt M (s 2) (s 0) (s 3) (s 1)) (by apply dMul)
  obtain ⟨j,hj,he⟩ := select hr (fun _ hx => ⟨_,C.bound hx H.unit_mem,C.pair hx H.unit_mem⟩)
  have eq (x) (hx : M.mem x G.carrier) : M.app j x = M.productAt f x H.id :=
    (value_mul (M := M) C.graph (he _ hx)).symm
  refine ⟨B,rfl,j,⟨hj,eq _ G.unit_mem,?_⟩,?_⟩
  · intro x y hx hy
    change _ = M.productAt m _ _
    rw [eq _ (prod_mem G hx hy),eq _ hx,eq _ hy,mul _ _ _ _ hx H.unit_mem hy H.unit_mem]
    exact congrArg (M.productAt f (G.prod x y)) (H.unit_law _ H.unit_mem).1.symm
  · intro x y hx hy h
    have h' : MulAt M f x H.id (M.app j y) := by rw [← h]; exact he x hx
    exact (C.unique h' (he y hy)).1

theorem second_injection (hd : M.Product G.carrier H.carrier d) : M.AtMost H.carrier d := by
  obtain ⟨r,hr⟩ := M.relate H.carrier d (M.env G.id)
    (fun s => s 1 = M.ordered (s 2) (s 0)) (by sets16410)
  exact disjoint_codes hr (fun _ h => ⟨_,(hd _).mpr ⟨_,_,G.unit_mem,h,rfl⟩,rfl⟩)
    (fun _ _ _ _ _ _ h h' => (ordered_inj (M := M) (h.symm.trans h')).2)

theorem enlarge (hk : M.InfiniteCard k) (hg : M.AtMost G.carrier k)
    (hh : M.Equinum H.carrier k) :
    ∃ B : GroupCode M, B.carrier = k ∧ ∃ j, Embedding G B j := by
  obtain ⟨D,hd⟩ := M.cartesian G.carrier H.carrier
  have le := prod_le (M := M) hk hd hg (small_of_equinum (M := M) hh)
  have ge := trans (M := M) (sym_bound (M := M) hh) (second_injection (G := G) (H := H) hd)
  obtain ⟨f,hf,i,o⟩ := antisymm (M := M) le ge
  exact Coords.pad (G := G) (H := H) ⟨hd,hf,i,o⟩

theorem pad_K (h : M.Equinum (M.power M.omega) M.K) (hg : M.AtMost G.carrier M.K) :
    ∃ B : GroupCode M, B.carrier = M.K ∧ ∃ j, Embedding G B j := by
  obtain ⟨H,he⟩ := power_group M M.omega
  exact enlarge (G := G) (H := H) M.laws.K_spec.1 hg (by rw [he]; exact h)

end IU16410.Spectrum
