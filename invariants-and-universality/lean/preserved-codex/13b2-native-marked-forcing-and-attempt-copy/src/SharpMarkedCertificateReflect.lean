import SharpMarkedBadRank
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}

theorem sharp_ambient_certificate_reflects (M : Presentation O)
    {B U J R K c : V.obj}
    (uc : sharpLiteralConstructible V B U) (pc : sharpLiteralConstructible V B M.carrier)
    (kc : sharpLiteralConstructible V B K) (ks : V.sub K R) (kh : Certificate O K)
    (maxi : ∀ C, sharpLiteralConstructible V B C → V.sub C R → Certificate O C → V.sub C K)
    (pairs : V.Product U U J) (rows : V.Product M.carrier J R) (trans : V.isTrans U)
    (hc : Certificate O c) {p a b : V.obj} (au : V.mem a U) (bu : V.mem b U)
    (t : Triples O c p a b) : Triples O K p a b := by
  refine ⟨t.1,?_⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨k,bank,ok,bm,down⟩ := sharp_ground_rank_bank V U
  let env := push M.carrier (push U (push c (push K (V.env bank))))
  obtain ⟨Bad,rBad⟩ := V.cut k env
    (fun s => sharpBadCertRow V (s 0) (s 1) (s 2) (s 3) (s 4) (s 5)) (sharp_bad_cert_row_def V)
  change ∀ m, V.mem m Bad ↔ V.mem m k ∧ sharpBadCertRow V m M.carrier U c K bank at rBad
  obtain ⟨v,vk,hv,_⟩ := sharp_bad_row_bound M ok bm au bu t bad
  obtain ⟨m,mb,min⟩ := V.laws.foundation Bad (nonempty_set ((rBad _).mpr ⟨vk,hv⟩))
  obtain ⟨mk,i,x,y,rx,ry,z,ip,xu,yu,hx,hy,lx,ly,rfl,it,nit⟩ := (rBad m).mp mb
  have xeq := map_at bm hx
  have yeq := map_at bm hy
  rw [← xeq] at lx
  rw [← yeq] at ly
  have om := ord_mem ok mk
  have xchild (q d : V.obj) (ed : IU11121.Forcing.Entry O q d x) :
      V.mem d U ∧ V.mem (V.app bank d) m := by
    obtain ⟨du,dk⟩ := sharp_marked_name_child_rank trans down ok bm xu ed
    exact ⟨du,lx.elim (fun z => om.1 _ z _ dk) (fun e => e ▸ dk)⟩
  have ychild (q d : V.obj) (ed : IU11121.Forcing.Entry O q d y) :
      V.mem d U ∧ V.mem (V.app bank d) m := by
    obtain ⟨du,dk⟩ := sharp_marked_name_child_rank trans down ok bm yu ed
    exact ⟨du,ly.elim (fun z => om.1 _ z _ dk) (fun e => e ▸ dk)⟩
  have noSmall (r u v : V.obj) (uu : V.mem u U) (vu : V.mem v U)
      (um : V.mem (V.app bank u) m) (vm : V.mem (V.app bank v) m)
      (ht : Triples O c r u v) : Triples O K r u v := by
    refine ⟨ht.1,?_⟩
    apply Classical.byContradiction
    intro hf
    obtain ⟨n,nk,bn,en⟩ := sharp_bad_row_bound M ok bm uu vu ht hf
    exact min _ (en.elim (fun e => e.symm ▸ um) (fun e => e.symm ▸ vm))
      ((rBad n).mpr ⟨nk,bn⟩)
  have io := (M.valid i).mp ip
  obtain ⟨ab,ba⟩ := hc i x y ⟨io,it⟩
  have ab' : IU11121.Forcing.Forward O (Triples O K) i x y := by
    intro q u rq eu
    obtain ⟨r,v,rr,ev,h⟩ := ab q u rq eu
    obtain ⟨uu,um⟩ := xchild q u eu
    obtain ⟨vu,vm⟩ := ychild r v ev
    exact ⟨r,v,rr,ev,noSmall r u v uu vu um vm h⟩
  have ba' : IU11121.Forcing.Forward O (Triples O K) i y x := by
    intro q u rq eu
    obtain ⟨r,v,rr,ev,h⟩ := ba q u rq eu
    obtain ⟨uu,um⟩ := ychild q u eu
    obtain ⟨vu,vm⟩ := xchild r v ev
    exact ⟨r,v,rr,ev,noSmall r u v uu vu um vm h⟩
  have tr := sharp_literal_constructible_transitive V B
  have row : V.atPair R i (V.ordered x y) :=
    (rows _).mpr ⟨i,V.ordered x y,ip,(pairs _).mpr ⟨x,y,xu,yu,rfl⟩,rfl⟩
  exact nit (sharp_greatest_internal_insert kc ks kh maxi (tr _ _ pc ip) (tr _ _ uc xu)
    (tr _ _ uc yu) io row ab' ba').2

end IU13B2.Dyadic.InternalTree.Loom
