import IU11121RowsCoordinateHits
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}

open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {P : Presentation O} {G₀ : Set V.obj}

variable {κ : Measured.Kind} {φ : Formula}
open IU11121.InternalTree
variable {c₀ e₀ a₀ b₀ c₁ e₁ a₁ b₁ h₀ h₁ B₀ B₁ : V.obj}
variable {ψ : Formula}

variable {st : V.obj → Forcing.Stage V.toSets}
variable {D₀ : MeasuredIteration V Z J}

theorem coordinate_generic [Countable V.obj] (gen : Generic D₀.order G₀) (mi : V.mem i J)
    (g : Generic (D₀.stages i).forcing (PrefixFilter D₀ G₀ i))
    (P : Presentation (V:=V) (D₀.stages i).forcing)
    {Q : Forcing.Order (extension P g).toSets}
    (val : ∀ x, g.mem x (g.name (D₀.stages i).carrier) ↔ Q.valid x)
    (ed : ∀ x y, HasEdge g.mem (g.name (D₀.stages i).relation) x y ↔ Forcing.Refines Q x y)
    (ne : ∃ x, Q.valid x) : Generic Q (CoordinateFilter D₀ G₀ i g) := by
  let W := extension P g
  let C : W.obj := g.name (D₀.stages i).carrier
  let E : W.obj := g.name (D₀.stages i).relation
  let R : Presentation (V:=W) Q :=
    ⟨C,E,val,fun x y => (edge_equiv W _ _ _).symm.trans (ed x y)⟩
  let F := CoordinateFilter D₀ G₀ i g
  have good : ∀ x ∈ F, Q.valid x := by
    rintro x ⟨_,_,_,e⟩
    exact ((ed _ _).mp e).2.1
  have gr (A : W.obj) : ∃ x ∈ F, DecidesAt Q (fun z => W.mem z A) x := by
    obtain ⟨T,hT⟩ := W.cut C (push A (W.env E))
      (fun z => W.mem (z 0) (z 1) ∨ ∀ q, W.atPair (z 2) q (z 0) → ¬ W.mem q (z 1))
      (by sets16410)
    have read (x) : W.mem x T ↔ Q.valid x ∧ DecidesAt Q (fun z => W.mem z A) x := by
      refine (hT _).trans (and_congr (val x) ?_)
      exact or_congr Iff.rfl (forall_congr' fun q =>
        imp_congr (R.edge q x) Iff.rfl)
    obtain ⟨z,mz⟩ := ne
    obtain ⟨p,pg,dom,hit⟩ := coordinate_hits gen mi g T ⟨z,(val _).mpr mz⟩ (by
      intro x mx
      have vx := (val _).mp mx
      by_cases h : ∃ y, Forcing.Refines Q y x ∧ W.mem y A
      · obtain ⟨y,yx,my⟩ := h
        exact ⟨y,(read _).mpr ⟨yx.1,.inl my⟩,(val _).mpr yx.1,(ed _ _).mpr yx⟩
      have misses : Misses Q (fun z => W.mem z A) x := fun y yx my => h ⟨y,yx,my⟩
      exact ⟨x,(read _).mpr ⟨vx,.inr misses⟩,mx,(ed _ _).mpr (Forcing.self vx)⟩)
    obtain ⟨v,t⟩ := (read (g.name (V.app p i))).mp hit
    exact ⟨g.name (V.app p i),⟨p,pg,dom,(ed _ _).mpr (Forcing.self v)⟩,t⟩
  obtain ⟨x,mx,_⟩ := gr W.empty
  refine ⟨⟨x,mx⟩,good,?_,?_,gr,fun σ θ => internal_decide good gr (internal_forces R σ θ),
    fun σ θ => internal_decide good gr (internal_bad R σ θ)⟩
  · rintro a ⟨p,pg,dom,m⟩ b le
    exact ⟨p,pg,dom,(ed _ _).mpr (((ed _ _).mp m).trans le)⟩
  rintro a ⟨p,pg,dp,ma⟩ b ⟨q,qg,dq,mb⟩
  obtain ⟨s,sg,sp,sq⟩ := gen.directed _ pg _ qg
  have ds := sp.2.2.1 _ dp
  have u := (ed _ _).mp (coordinate_refines gen mi g sg sp dp)
  have v := (ed _ _).mp (coordinate_refines gen mi g sg sq dq)
  exact ⟨_,⟨s,sg,ds,(ed _ _).mpr (Forcing.self u.1)⟩,
    u.trans ((ed _ _).mp ma),v.trans ((ed _ _).mp mb)⟩

end
end IU11121.Spectra.FreshRows
