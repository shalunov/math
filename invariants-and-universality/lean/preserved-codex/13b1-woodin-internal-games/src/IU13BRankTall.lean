import IU13BRankHeight

/-! A countable family of covers can be met while retaining unbounded
intrinsic height. Equality at the finite word is required, not just
agreement at a bounded number of coded coordinates. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {F d W P t b a e s n i j k x y f g h u v α β γ : M.obj}
variable {A B C D E H I J K L R S T U V X Y Z : M.obj}
namespace Height
variable {G O Q r l p z : M.obj}

def tall (M : ZFCModel.{u}) (o O d H D s : M.obj) :=
  ∀ β, M.mem β O → ∃ z x, M.mem z D ∧ M.atPair H z x ∧ high M o d x s β

theorem dTall (M : ZFCModel.{u}) (o O d H D' s : Nat) :
    M.D (fun u => tall M (u o) (u O) (u d) (u H) (u D') (u s)) := by
  unfold tall
  repeat first | apply dHigh | apply ZFCModel.D.some | apply ZFCModel.D.every |
    apply ZFCModel.D.both | apply ZFCModel.D.imp | apply ZFCModel.D.atPair | apply ZFCModel.D.atom

def nextAt (M : ZFCModel.{u}) (o d H D s j β : M.obj) :=
  ∃ U v z x, j = M.ordered U v ∧ child M o s v ∧ M.mem z D ∧ M.mem z U ∧
    M.atPair H z x ∧ high M o d x v β

theorem dNext (M : ZFCModel.{u}) (o d H D' s j β : Nat) :
    M.D (fun u => nextAt M (u o) (u d) (u H) (u D') (u s) (u j) (u β)) := by
  unfold nextAt child
  repeat first | apply dHigh | apply ZFCModel.D.graph | apply ZFCModel.D.succEq |
    apply ZFCModel.D.sub | apply ZFCModel.D.some | apply ZFCModel.D.atPair |
    apply ZFCModel.D.orderedEq | apply ZFCModel.D.both | apply ZFCModel.D.atom

theorem refine_height (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (a : M.sub D X) (k : tall M M.omega M.omegaOne d H D s) (cov : Cover M M.omega X C)
    (p : M.Map s n M.omega) (hn : M.mem n M.omega) :
    ∃ B v, M.sub B D ∧ M.Map v (M.succ n) M.omega ∧ M.sub s v ∧
      (∃ U, M.mem U C ∧ M.sub B U) ∧ tall M M.omega M.omegaOne d H B v ∧
      ∀ z, M.mem z B → ∃ x, M.atPair H z x ∧ present M d x v := by
  obtain ⟨I,u⟩ := M.cartesian C F
  obtain ⟨R,b⟩ := M.relate I M.omegaOne (push M.omega (push d (push H (push D (M.env s)))))
    (fun l => nextAt M (l 2) (l 3) (l 4) (l 5) (l 6) (l 0) (l 1))
    (by apply dNext)
  change M.Rel I M.omegaOne R (nextAt M M.omega d H D s) at b
  obtain ⟨j,hj,r⟩ := cofinal_cell b (count_product u cov.1 ⟨d,m,inj⟩) (fun β hβ => by
    obtain ⟨α,hα,e⟩ := larger (first M) hβ
    obtain ⟨z,x,hz,v,g⟩ := k _ hα
    obtain ⟨y,q,t⟩ := g.next e
    obtain ⟨U,hU,i⟩ := cov.2.2 _ (a _ hz)
    have hy := (w _).mpr ⟨_,M.laws.infinity.1.2 _ hn,(q.info p).1⟩
    exact ⟨_,(u _).mpr ⟨U,y,hU,hy,rfl⟩,U,y,z,x,rfl,q,hz,i,v,t⟩)
  obtain ⟨U,v,hU,_,rfl⟩ := (u _).mp hj
  have many (β) (hβ : M.mem β M.omegaOne) :
      child M M.omega s v ∧ ∃ z x, M.mem z D ∧ M.mem z U ∧ M.atPair H z x ∧
        high M M.omega d x v β := by
    obtain ⟨γ,hγ,q,_,_,z,x,e,l,f,g,i,t⟩ := r _ hβ
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    exact ⟨l,z,x,f,g,i,t.lower w m hγ q⟩
  obtain ⟨B,l⟩ := M.cut D (push U (push H (push d (M.env v))))
    (fun q => M.mem (q 0) (q 1) ∧
      ∃ x, M.atPair (q 2) (q 0) x ∧ present M (q 3) x (q 4))
    (by unfold present; int16410)
  change ∀ z, M.mem z B ↔ M.mem z D ∧ M.mem z U ∧ ∃ x, M.atPair H z x ∧ present M d x v at l
  obtain ⟨f,g⟩ := (many _ M.laws.omegaOne_spec.2.1).1.info p
  refine ⟨B,v,fun _ h => ((l _).mp h).1,f,g,⟨U,hU,fun _ h => ((l _).mp h).2.1⟩,?_,
    fun _ h => ((l _).mp h).2.2⟩
  intro β hβ
  obtain ⟨z,x,t,o,i,a⟩ := (many _ hβ).2
  exact ⟨z,x,(l _).mpr ⟨t,o,x,i,a.node⟩,i,a⟩

end Height
end IU13B.ModelBT.Wadge.Rank
