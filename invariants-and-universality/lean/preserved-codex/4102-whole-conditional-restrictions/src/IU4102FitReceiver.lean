import IU4102MatchOriginal

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU311Internal IU4101RawPayload
open IU4101BottomBoard IU4101ZeroPrefix Classical
noncomputable section
namespace IU4102.Native
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] instRosterMem
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {X Y B T x y f g p q z₀ d v j k i a w I z o e N₀ h c₀ c₁ p₀ p₁ e₀ e₁ q₀ q₁ V₀ V₁ : M.obj}

open IU4101Fusion IU4101Chart IU4101CanonicalRawPoint IU4102PreparedSplit
open IU4101LookupPoolAlignment IU4101Lock

theorem observedClasses {V : Type u} [Membership V V] (H : IU4102.ZF V)
    {a X R t f u v B C : V}
    (gt : IU4102.graph t (IU4102.el X) (IU4102.cls (IU4102.el X) (IU4102.meet R a)))
    (rt : ∀ x S, IU4102.val t x S → IU4101.rawClass X R a x S)
    (ux : u ∈ X) (vx : v ∈ X) (ub : IU4101.rawClass X R a u B)
    (vc : IU4101.rawClass X R a v C) :
    IU4101.kernel f B C ↔ Observed t f u v := by
  obtain ⟨D,ud⟩ := IU4103.total gt ux
  obtain ⟨E,ve⟩ := IU4103.total gt vx
  have eb := IU4103.ext H fun z => (rt _ _ ud z).trans (ub z).symm
  have ec := IU4103.ext H fun z => (rt _ _ ve z).trans (vc z).symm
  subst D E
  constructor
  · rintro ⟨z,bz,cz⟩
    exact ⟨B,C,z,ud,ve,bz,cz⟩
  rintro ⟨D,E,z,l,r,dz,ez⟩
  exact ⟨z,(IU4103.unique gt l ud) ▸ dz,(IU4103.unique gt r ve) ▸ ez⟩

theorem OriginalFit.simultaneous (s : Setting M) (ad : IU4102.AD M.omega)
    (works : OriginalFit s) : IU4101.Simultaneous M.omega s.P.X s.P.O s.J s.P.a := by
  intro θ F₀ ht ls
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  obtain ⟨b,t,I,z,o,e,N,h,u,v,T,S,J,U,D,D₀,d,m,act,g,guards⟩ := guardedOriginal s ad ht ls
  have phy := g.physical
  have ranks := phy.disagreement.ranks
  have fit := works _ _ _ _ _ _ _ act phy.numbering phy.bank
  refine ⟨route s b,J,g.recoded.raw,g.recoded.borel,ranks,g.recoded.preserves,?_⟩
  intro i f B x y w w' A C fi ib xw yw wa wc
  have wx := (IU4103.typed g.recoded.raw xw).2
  have w'x := (IU4103.typed g.recoded.raw yw).2
  have ba := (IU4103.typed ranks ib).2
  refine (observedClasses s.P.H phy.classes phy.read wx w'x wa wc).trans ⟨?_,?_⟩
  · intro hit
    obtain ⟨hx,rfl⟩ := ((route_exact s b act).2 _ _).mp xw
    obtain ⟨hy,rfl⟩ := ((route_exact s b act).2 _ _).mp yw
    have fx := (act.reads x _).mpr ⟨hx,rfl⟩
    have fy := (act.reads y _).mpr ⟨hy,rfl⟩
    have gf := ls.2 i f fi
    have first := observedTop s.P.H diag phy.classes phy.read gf (IU4103.typed act.graph fx).2
      wx (landing s b act hx fx).2.2
    have last := observedTop s.P.H diag phy.classes phy.read gf (IU4103.typed act.graph fy).2
      w'x (landing s b act hy fy).2.2
    have whole := (first.join phy.classes gf hit).join phy.classes gf last.reverse
    apply Classical.byContradiction
    intro diff
    obtain ⟨k,c,c',kb,_,_,pair,left|right⟩ := least_pair s b act hx hy ba diff
    · exact fit.separate s b ad phy guards (swap_earlier s b pair.prior) left fi ib kb whole.reverse
    exact fit.separate s b ad phy guards pair.prior right fi ib kb whole
  intro meet
  exact phy.agreement w w' wx w'x ((g.domain w).mp (IU4103.typed g.range xw).2).2
    ((g.domain w').mp (IU4103.typed g.range yw).2).2 i f B fi ib
    ((g.exact B ba x y w w' xw yw).mp meet)

theorem OriginalFit.pairs (s : Setting M) (ad : IU4102.AD M.omega)
    (works : OriginalFit s) : PairRecoding M.omega s.P.a s.P.X s.P.O s.J s.B s.E := by
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  exact (diag.pairCriterion s.P.H s.P.hw s.trees.height s.trees.ladders s.tower).mpr
    (works.simultaneous s ad)

theorem printedFromFiniteFit {V : Type u} [Membership V V]
    (works : ∀ {M : Model.{u}} (s : Setting M), IU4102.AD M.omega → OriginalFit s) :
    IU4102.statement V :=
  printedFromPairRecoding fun s ad => (works s ad).pairs s ad

#print axioms observedClasses
#print axioms OriginalFit.simultaneous
#print axioms OriginalFit.pairs
#print axioms printedFromFiniteFit
end IU4102.Native
