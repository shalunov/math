import IU13BRankTall

/-! A path through the internal states of unbounded height. The first
coordinate is the length of the finite word. This time the domain can
be a full set of real codes or a product with Baire witnesses. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {F d W P t b a e s n i j k x y f g h u v α β γ : M.obj}
variable {A B C D E H I J K L R S T U V X Y Z : M.obj}
namespace Height
variable {G O Q r l p z : M.obj}

def state (M : ZFCModel.{u}) (o O d H X z : M.obj) :=
  ∃ n D s, Row M z n D s ∧ M.mem n o ∧ M.sub D X ∧ M.Map s n o ∧ tall M o O d H D s ∧
    ∀ y, M.mem y D → ∃ x, M.atPair H y x ∧ present M d x s

theorem domain_set (w : words M F) (d H X : M.obj) :
    ∃ J, ∀ z, M.mem z J ↔ state M M.omega M.omegaOne d H X z := by
  obtain ⟨I,p⟩ := M.cartesian (M.power X) F
  obtain ⟨Q,q⟩ := M.cartesian M.omega I
  obtain ⟨J,k⟩ := M.cut Q (push M.omega (push M.omegaOne (push d (push H (M.env X)))))
    (fun s => state M (s 1) (s 2) (s 3) (s 4) (s 5) (s 0))
    (by unfold state present
        repeat first | apply dTall | apply def_row | apply ZFCModel.D.graph |
          apply ZFCModel.D.sub | apply ZFCModel.D.some | apply ZFCModel.D.atPair |
          apply ZFCModel.D.imp | apply ZFCModel.D.every | apply ZFCModel.D.both |
          apply ZFCModel.D.atom)
  refine ⟨J,fun z => ⟨fun a => ((k _).mp a).2,fun h => (k _).mpr ⟨?_,h⟩⟩⟩
  obtain ⟨n,B,s,⟨_,rfl,rfl⟩,hn,a,b,_⟩ := h
  exact (q _).mpr ⟨_,_,hn,(p _).mpr ⟨_,_,(M.laws.power_spec _ _).mpr a,
    (w _).mpr ⟨n,hn,b⟩,rfl⟩,rfl⟩

structure Path (M : ZFCModel.{u}) (d H X e u J A : M.obj) : Prop where
  map : M.Map u M.omega J
  desc : ∀ z, M.mem z J ↔ state M M.omega M.omegaOne d H X z
  root : PairAt M u M.empty A M.empty
  step : ∀ i, M.mem i M.omega → advance M e (M.app u i) (M.app u (M.succ i))

theorem descent (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (k : Book M M.omega X K) (v : M.Map e M.omega K)
    (sub : M.sub A X) (l : tall M M.omega M.omegaOne d H A M.empty) :
    ∃ J u B, M.sub B A ∧ Path M d H X e u J B := by
  obtain ⟨J,f⟩ := domain_set w d H X
  obtain ⟨R,h⟩ := M.relate J J (M.env e)
    (fun a => advance M (a 2) (a 0) (a 1))
    (by unfold advance
        repeat first | apply def_row | apply ZFCModel.D.succEq | apply ZFCModel.D.sub |
          apply ZFCModel.D.some | apply ZFCModel.D.atPair | apply ZFCModel.D.both |
          apply ZFCModel.D.atom)
  change M.Rel J J R (advance M e) at h
  obtain ⟨g,p,q⟩ := select h (fun z hz => by
    obtain ⟨n,D,s,j,hn,a,y,t,_⟩ := (f _).mp hz
    obtain ⟨B,u,b,r,i,⟨U,l,c⟩,o,x⟩ := refine_height w m inj a t (k.2 _ (v.2 _ hn).1) y hn
    exact ⟨_,(f _).mpr ⟨_,_,_,⟨_,rfl,rfl⟩,M.laws.infinity.1.2 _ hn,fun _ z => a _ (b _ z),r,o,x⟩,
      n,D,s,_,B,u,_,U,j,⟨_,rfl,rfl⟩,rfl,b,i,(v.2 _ hn).2,l,c⟩)
  obtain ⟨B,r⟩ := M.cut A (push H (push d (M.env M.empty)))
    (fun a => ∃ x, M.atPair (a 1) (a 0) x ∧ present M (a 2) x (a 3)) (by unfold present; int16410)
  change ∀ y, M.mem y B ↔ M.mem y A ∧ ∃ x, M.atPair H y x ∧ present M d x M.empty at r
  have big : tall M M.omega M.omegaOne d H B M.empty := by
    intro β hβ
    obtain ⟨z,x,hz,i,a⟩ := l _ hβ
    exact ⟨z,x,(r _).mpr ⟨hz,x,i,a.node⟩,i,a⟩
  have start : M.mem (M.ordered M.empty (M.ordered B M.empty)) J :=
    (f _).mpr ⟨_,_,_,⟨_,rfl,rfl⟩,M.laws.infinity.1.1,fun _ j => sub _ ((r _).mp j).1,
      ⟨fun _ g => (M.laws.empty_spec _ g).elim,fun _ g => (M.laws.empty_spec _ g).elim⟩,
      big,fun _ g => ((r _).mp g).2⟩
  obtain ⟨u,t,o⟩ := M.iterate p start
  refine ⟨J,u,B,fun _ j => ((r _).mp j).1,t,f,⟨_,o.1,_,rfl,rfl⟩,?_⟩
  intro i hi
  rw [M.run_eval p t o i hi]
  exact q _ (t.2 _ hi).1

end Height
end IU13B.ModelBT.Wadge.Rank
