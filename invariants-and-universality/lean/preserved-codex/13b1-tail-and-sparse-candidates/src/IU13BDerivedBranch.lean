import IU13BDerivedChain

namespace IU13B1.Derived
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
variable {M : ZFCModel.{0}} {X N j A B U a b d f g t R S Y H κ δ l z : M.obj}
set_option maxHeartbeats 2300000

theorem chain_path (tx : M.isTrans X) (o : M.mem M.omega X) (q : M.mem R X)
    (l : M.mem f X) (v : M.Map f M.omega (M.power κ)) (a : Chain M X M.omega R f) :
    ∃ b, M.Map b M.omega κ ∧ ∀ i, M.mem i M.omega →
      M.mem (M.app b i) (M.app f i) ∧ M.atPair R (M.app b i) (M.app b (M.succ i)) := by
  obtain ⟨b,t,k⟩ := a
  obtain ⟨T,s⟩ := M.relate M.omega κ (M.env b)
    (fun r => M.atPair (r 2) (r 0) (r 1)) (by int16410)
  change M.Rel M.omega κ T (fun x y => M.atPair b x y) at s
  have row (i) (hi : M.mem i M.omega) :
      ∃ y z, M.mem y (M.app f i) ∧ M.atPair b i y ∧ M.atPair b (M.succ i) z ∧
        M.atPair R y z ∧ ∀ u, M.atPair b i u → u = y := by
    have ix := tx _ o _ hi
    obtain ⟨Y,Yx,y,yx,h,hx,z,zx,r,e,m,n,u,g,d⟩ := k i ix hi
    have eq : h = M.succ i := by
      apply M.laws.ext
      intro p
      rw [M.mem_succ]
      exact ⟨fun l => (n _ (tx _ hx _ l)).mp l,fun l => (n _ (l.elim (tx _ ix _) (fun p =>
        p.symm ▸ ix))).mpr l⟩
    subst h
    have j := (Emb.link_iff tx l ix Yx).mp r
    refine ⟨y,z,by rw [map_at v j]; exact m,(Emb.link_iff tx t ix yx).mp e,
      (Emb.link_iff tx t hx zx).mp u,(Emb.link_iff tx q yx zx).mp g,?_⟩
    intro x w
    have xx := Emb.edge_mem tx t w
    exact d _ xx ((Emb.link_iff tx t ix xx).mpr w)
  obtain ⟨g,m,e⟩ := select s (fun i l => by
    obtain ⟨y,_,a,w,_⟩ := row i l
    exact ⟨y,(M.laws.power_spec _ _).mp (v.2 i l).1 _ a,w⟩)
  refine ⟨g,m,?_⟩
  intro i hi
  obtain ⟨y,z,a,_,p,r,d⟩ := row i hi
  obtain ⟨_,_,_,_,_,_,d'⟩ := row (M.succ i) (M.laws.infinity.1.2 _ hi)
  rw [d _ (e i hi),(d' _ (e _ (M.laws.infinity.1.2 _ hi))).trans (d' _ p).symm]
  exact ⟨a,r⟩

end IU13B1.Derived
