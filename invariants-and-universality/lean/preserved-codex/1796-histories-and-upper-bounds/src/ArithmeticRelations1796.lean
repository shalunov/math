import SignedDifferences1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {S z t v r f : M.obj} {a b c d : MagnitudeCut s}

def PartCode (M : ZFCModel.{0}) (Q R O I z a b : M.obj) :=
  M.mem a R ∧ M.mem b R ∧ ((z = M.ordered O a ∧ b = Q) ∨
    (z = M.ordered I b ∧ a = Q ∧ b ≠ Q))

def RepCode (M : ZFCModel.{0}) (Q R O I f z a b : M.obj) :=
  ∃ x y t, PartCode M Q R O I z x y ∧ Mult M f a y t ∧ Mult M f b x t

theorem part_code (s : ScalarSystem M) {i j : M.obj} :
    PartCode M s.Q s.R M.empty M.one z i j ↔
    ∃ x y : MagnitudeCut s, x.obj = i ∧ y.obj = j ∧ Parts z x y := by
  constructor
  · rintro ⟨u,w,h⟩
    refine ⟨⟨i,u⟩,⟨j,w⟩,rfl,rfl,?_⟩
    rcases h with ⟨r,k⟩|⟨r,k,n⟩
    · exact .inl ⟨r,MagnitudeCut.unique k⟩
    exact .inr ⟨r,MagnitudeCut.unique k,fun e => n (congrArg MagnitudeCut.obj e)⟩
  rintro ⟨x,y,rfl,rfl,h⟩
  refine ⟨x.valid,y.valid,?_⟩
  rcases h with ⟨r,rfl⟩|⟨r,rfl,n⟩
  · exact .inl ⟨r,rfl⟩
  exact .inr ⟨r,rfl,fun e => n (MagnitudeCut.unique e)⟩

theorem Parts.coded (h : Parts z a b) : PartCode M s.Q s.R M.empty M.one z a.obj b.obj :=
  (part_code s).mpr ⟨a,b,rfl,rfl,h⟩

theorem rep_code (a b : MagnitudeCut s) :
    RepCode M s.Q s.R M.empty M.one s.f z a.obj b.obj ↔ Represents z a b := by
  constructor
  · rintro ⟨_,_,w,k,p,q⟩
    obtain ⟨i,j,rfl,rfl,t⟩ := (part_code s).mp k
    exact ⟨i,j,t,MagnitudeCut.unique (((val_plus _ _).mp p).trans ((val_plus _ _).mp q).symm)⟩
  rintro ⟨i,j,q,g⟩
  exact ⟨_,_,_,q.coded,(val_plus a j).mpr rfl,(val_plus b i).mpr (congrArg MagnitudeCut.obj g.symm)⟩

def SignedOp (M : ZFCModel.{0}) (S r : M.obj) :=
  ∃ V, M.Product S S V ∧ M.Map r V S

theorem signed_binary {p : M.obj → M.obj → M.obj → Prop} {V}
    (u : M.Product S S V) (k : M.Rel V S r (fun v w => ∃ x y, v = M.ordered x y ∧ p x y w))
    (h : ∀ x y, M.mem x S → M.mem y S → ∃ w, M.mem w S ∧ p x y w) :
    ∃ f, SignedOp M S f ∧ ∀ x y, M.mem x S → M.mem y S → p x y (joinVal M f x y) := by
  obtain ⟨f,m,e⟩ := ZFCModel.select k (fun v hv => by
    obtain ⟨x,y,hx,hy,rfl⟩ := (u _).mp hv
    obtain ⟨w,b,o⟩ := h _ _ hx hy
    exact ⟨w,b,_,_,rfl,o⟩)
  refine ⟨f,⟨V,u,m⟩,fun x y hx hy => ?_⟩
  obtain ⟨x',y',d,l⟩ := e _ (prod_hit u hx hy)
  obtain ⟨rfl,rfl⟩ := ordered_inj d
  exact l

end IU1796.History
