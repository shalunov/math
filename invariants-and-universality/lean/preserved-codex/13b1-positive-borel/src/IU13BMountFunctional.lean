import IU13BMountProgram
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

namespace HullCode
variable {f h b c d t' v' w' I' : M.obj}

theorem minimal_code (rc : RegularCut M X α H B) (sub : M.sub U B)
    (ex : ∃ c, M.mem c U) :
    ∃ c, M.mem c U ∧ ∀ b q i d, c = M.ordered b q → M.atPair q i d → ¬ M.mem d U := by
  obtain ⟨S,z⟩ := M.cut α (push H (M.env U))
    (fun s => ∃ D c, M.atPair (s 1) (s 0) D ∧ M.mem c D ∧ M.mem c (s 2)) (by sets16410)
  change ∀ i, M.mem i S ↔ M.mem i α ∧ ∃ D c, M.atPair H i D ∧ M.mem c D ∧ M.mem c U at z
  obtain ⟨u,m⟩ := ex
  obtain ⟨a,ha,D,p,e,_⟩ := rc.common_level (sub u m) (sub u m)
  have r := (z _).mpr ⟨ha,D,u,p,e,m⟩
  obtain ⟨j,js,low⟩ := M.laws.foundation _ (nonempty_set r)
  obtain ⟨ja,C,v,h,vc,vu⟩ := (z _).mp js
  have vx := rc.hist.trans _ rc.inner _ (sub _ vu)
  obtain ⟨i,ij,T,t,l⟩ := (rc.hist.read (below_top ja) h vx).mp vc
  have ia := rc.hist.ord.1 _ ja _ ij
  have st := rc.hist.transitive (below_top ia) t
  refine ⟨v,vu,?_⟩
  rintro b q k d rfl kd du
  have bq := l (M.pair b q) ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  have qt := st _ bq _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  exact low _ ij ((z _).mpr ⟨ia,T,d,t,edge_mem st qt kd,du⟩)

theorem Checked.functional (rc : RegularCut M X α H B) (g : Rules M B A K)
    (a : Checked M B K I) (a' : Checked M B K I')
    (u : M.atPair I c x) (v : M.atPair I' c y) : x = y := by
  by_contra ne
  obtain ⟨U,r⟩ := M.cut B (push I (M.env I'))
    (fun s => ∃ x y, M.atPair (s 1) (s 0) x ∧ M.atPair (s 2) (s 0) y ∧ x ≠ y)
    (by sets16410)
  change ∀ c, M.mem c U ↔ M.mem c B ∧ ∃ x y, M.atPair I c x ∧ M.atPair I' c y ∧ x ≠ y at r
  obtain ⟨p,pu,l⟩ := minimal_code rc (fun _ w => ((r _).mp w).1)
    ⟨c,(r _).mpr ⟨(a _ _ u).1,x,y,u,v,ne⟩⟩
  obtain ⟨_,_,_,u',v',n⟩ := (r _).mp pu
  obtain ⟨b,q,i,d,x,y,h,k,s,t,no⟩ := a.child u' a' v' g n
  exact l _ _ _ _ h k ((r _).mpr ⟨(a _ _ s).1,x,y,s,t,no⟩)
end HullCode
end IU13B1.Neeman
