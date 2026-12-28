import IU13BNativeMSLegalStock

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem actual_legal_descending_trace_extract {Y V D N R H : M.obj}
    (ym : M.Map Y M.omega V) (hm : M.Map H M.omega N)
    (shape : ∀ x, M.mem x N → ∃ i a, x = M.ordered i a ∧ LegalRankNode M Y D M.omega i a)
    (r : M.Rel N N R (LegalRankEdge M))
    (descending : ∀ n, M.mem n M.omega → M.atPair R (M.app H (M.succ n)) (M.app H n)) :
    ∃ J G, M.Map J M.omega M.omega ∧ M.InjOn J M.omega ∧
      M.Map G M.omega (M.sUnion V) ∧
      (∀ i, M.mem i M.omega → LegalRankNode M Y D M.omega (M.app J i) (M.app G i)) ∧
      (∀ j, M.mem j M.omega → ∀ i, M.mem i j →
        M.mem (M.app J i) (M.app J j) ∧ M.sub (M.app G i) (M.app G j)) := by
  obtain ⟨W,w⟩ := M.relate M.omega M.omega (M.env H)
    (fun q => ∃ x a, M.atPair (q 2) (q 0) x ∧ x = M.ordered (q 1) a) (by sets16410)
  change M.Rel M.omega M.omega W (fun i n =>
    ∃ x a, M.atPair H i x ∧ x = M.ordered n a) at w
  obtain ⟨J,jm,jread⟩ := select w (by
    intro i iw
    obtain ⟨n,a,e,p⟩ := shape _ (hm.2 _ iw).1
    exact ⟨n,p.1,_,a,(hm.2 _ iw).2,e⟩)
  have t : ∀ a, M.mem a (M.sUnion V) ↔ ∃ u, M.mem u V ∧ M.mem a u := M.laws.union_spec _
  obtain ⟨Z,z⟩ := M.relate M.omega (M.sUnion V) (M.env H)
    (fun q => ∃ x n, M.atPair (q 2) (q 0) x ∧ x = M.ordered n (q 1)) (by sets16410)
  change M.Rel M.omega (M.sUnion V) Z (fun i a =>
    ∃ x n, M.atPair H i x ∧ x = M.ordered n a) at z
  obtain ⟨G,gm,gread⟩ := select z (by
    intro i iw
    obtain ⟨n,a,e,p⟩ := shape _ (hm.2 _ iw).1
    obtain ⟨A,ya,aa⟩ := p.2.1
    have AV := map_at ym ya ▸ (ym.2 _ p.1).1
    exact ⟨a,(t _).mpr ⟨A,AV,aa⟩,_,n,(hm.2 _ iw).2,e⟩)
  have repr i (iw : M.mem i M.omega) :
      M.app H i = M.ordered (M.app J i) (M.app G i) ∧
      LegalRankNode M Y D M.omega (M.app J i) (M.app G i) := by
    obtain ⟨x,a,jx,je⟩ := jread _ iw
    obtain ⟨y,n,gy,ge⟩ := gread _ iw
    rw [←map_at hm jx] at je
    rw [←map_at hm gy] at ge
    obtain ⟨e,_⟩ := ordered_inj (M := M) (ge.symm.trans je)
    have code := e ▸ ge
    obtain ⟨i',a',e',p⟩ := shape _ (hm.2 _ iw).1
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (e'.symm.trans code)
    exact ⟨code,p⟩
  have dom {a b} (ab : M.atPair R a b) : M.mem a N ∧ M.mem b N := by
    obtain ⟨x,y,hx,hy,p⟩ := r.1 _ ab
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) p
    exact ⟨hx,hy⟩
  have trans x y z (xy : M.atPair R x y) (yz : M.atPair R y z) : M.atPair R x z := by
    obtain ⟨i,j,a,b,hx,hy,ij,ab⟩ := (r.2 _ _ (dom xy).1 (dom xy).2).mp xy
    obtain ⟨k,i',c,a',hy',hz,ki,ca⟩ := (r.2 _ _ (dom yz).1 (dom yz).2).mp yz
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (hy'.symm.trans hy)
    obtain ⟨l,t,hx',p⟩ := shape _ (dom xy).1
    obtain ⟨rfl,_⟩ := ordered_inj (M := M) (hx'.symm.trans hx)
    exact (r.2 _ _ (dom xy).1 (dom yz).2).mpr
      ⟨_,_,_,_,hx,hz,M.omega_ord.2.1 _ p.1 _ ij _ ki,fun u uC => ab _ (ca _ uC)⟩
  have isR := internal_order_descent_all hm trans descending
  have all j (jw : M.mem j M.omega) i (ij : M.mem i j) :
      M.mem (M.app J i) (M.app J j) ∧ M.sub (M.app G i) (M.app G j) := by
    have iw := M.omega_ord.1 _ jw _ ij
    obtain ⟨n,n',g,g',p,q,lt,sub⟩ :=
      (r.2 _ _ (hm.2 _ jw).1 (hm.2 _ iw).1).mp (isR _ jw _ ij)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (p.symm.trans (repr _ jw).1)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (q.symm.trans (repr _ iw).1)
    exact ⟨lt,sub⟩
  have inj : M.InjOn J M.omega := by
    intro a b aw bw e
    rcases M.omega_ord.2.2 _ _ aw bw with rfl | ab | ba
    · rfl
    · exact (not_self M _ (e ▸ (all _ bw _ ab).1)).elim
    · exact (not_self M _ (e.symm ▸ (all _ aw _ ba).1)).elim
  exact ⟨J,G,jm,inj,gm,fun i iw => (repr _ iw).2,all⟩

end IU13B1.Large
