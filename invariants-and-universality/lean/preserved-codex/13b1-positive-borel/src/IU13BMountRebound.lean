import IU13BMountCollect
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

theorem BoundedRead.rebound (h : BoundedRead M V μ G B)
    (y : Local M Y) (b : Bounds M Y) (my : M.mem μ Y) (vy : M.mem V Y)
    (c : RegularCut M Y α H J) (w : M.mem M.omega α) (small : NoCofinalMap M Y V α) :
    BoundedRead M V μ G J := by
  obtain ⟨I,iy,r⟩ := y.merge b my vy c.inner
  obtain ⟨a,ha,C,t,bd⟩ := c.partial_bound w small y vy iy (fun _ _ e => h.partial_value r e)
  have cy := edge_mem y.trans c.hist.book t
  have all x (xv : M.mem x V) : M.atPair I x (M.app G x) := by
    by_contra bad
    obtain ⟨U,u⟩ := M.cut V (push G (M.env I)) (fun s => ∃ v, M.atPair (s 1) (s 0) v ∧
      ¬ M.atPair (s 2) (s 0) v) (by sets16410)
    change ∀ d, M.mem d U ↔ M.mem d V ∧ ∃ v, M.atPair G d v ∧ ¬ M.atPair I d v at u
    obtain ⟨p,pu,l⟩ := h.wf U (fun _ m => ((u _).mp m).1)
      ⟨x,(u _).mpr ⟨xv,_,(h.total _ xv).1,bad⟩⟩
    obtain ⟨pv,v,e,no⟩ := (u _).mp pu
    have done z (zp : M.atPair μ z p) : M.atPair I z (M.app G z) := by
      have k := h.dom _ _ zp
      by_contra q
      exact l _ ((u _).mpr ⟨k,_,(h.total _ k).1,q⟩) zp
    obtain ⟨gy,sub⟩ := h.collect r y my iy vy cy bd pv done
    have j := (c.hist.read (at_top _ _) c.top gy).mpr ⟨a,ha,C,t,sub⟩
    have g := h.partial_adjoin r (c.hist.transitive (at_top _ _) c.top) pv done
    apply no
    rw [←h.unique _ _ e]
    exact (r.2 _ _ pv j).mpr ⟨_,y.add _ iy _ (y.ordered (y.trans _ vy _ pv) gy),g,
      (M.adjoin_iff _ _ _).mpr (.inr rfl)⟩
  exact ⟨h.wf,h.dom,fun i v => ⟨(h.total _ v).1,(h.partial_value r (all i v)).2.1⟩,h.unique,h.law⟩
end IU13B1.Neeman
