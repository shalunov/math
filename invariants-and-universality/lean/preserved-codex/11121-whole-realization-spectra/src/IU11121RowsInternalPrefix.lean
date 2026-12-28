import IU11121RowsEvaluationLift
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
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

theorem prefix_object (gen : Generic D₀.order G₀) (i : V.obj)
    (P : Presentation (D₀.stages i).forcing)
    (bc : BaseChange V W ι) (inside : ContainsFilter V W ι G₀ H₁) :
    ∃ T, ContainsFilter V W ι (PrefixFilter D₀ G₀ i) T := by
  obtain ⟨R,rd⟩ := V.relate D₀.presentation.carrier P.carrier (push i (V.env P.edges))
    (fun z => ∃ u, Forcing.Prefix V.toSets (z 0) (z 2) u ∧ V.atPair (z 3) u (z 1))
    (by unfold Forcing.Prefix; sets16410)
  have read (p q) (m : p ∈ G₀) (mq : V.mem q P.carrier) :
      V.atPair R p q ↔ ∃ u, Forcing.Prefix V.toSets p i u ∧
        Forcing.Refines (D₀.stages i).forcing u q := by
    rw [rd.2 _ _ ((D₀.presentation.valid _).mpr (gen.valid _ m)) mq]
    exact exists_congr fun _ => and_congr_right fun _ => P.edge _ _
  obtain ⟨T,ev⟩ := W.cut (ι P.carrier) (push H₁ (W.env (ι R)))
    (fun z => ∃ p, W.mem p (z 1) ∧ W.atPair (z 2) p (z 0)) (by sets16410)
  refine ⟨T,?_⟩
  intro w
  constructor
  · intro mw
    obtain ⟨m,p,mp,k⟩ := (ev _).mp mw
    obtain ⟨q,mq,rfl⟩ := (bc.members _ _).mp m
    obtain ⟨x,mx,rfl⟩ := (inside _).mp mp
    exact ⟨q,⟨x,mx,(read _ _ mx mq).mp ((bc.edge _ _ _).mp k)⟩,rfl⟩
  rintro ⟨q,⟨p,mp,u,pr,ref⟩,rfl⟩
  have mq := (P.valid _).mpr ref.2.1
  exact (ev _).mpr ⟨(bc.mem _ _).mpr mq,_,(inside.read bc _).mpr mp,
    (bc.edge _ _ _).mpr ((read _ _ mp mq).mpr ⟨u,pr,ref⟩)⟩

theorem filter_inside (P : Presentation O) (gen : Generic O G₀) :
    ∃ H, ContainsFilter V (extension P gen) (check P gen) G₀ H := by
  exact generic_object P gen

theorem prefix_embedding (gen : Generic D₀.order G₀) (i : V.obj)
    (P : Presentation (D₀.stages i).forcing)
    (g : Generic (D₀.stages i).forcing (PrefixFilter D₀ G₀ i)) :
    ∃ T j, ContainsFilter V (extension D₀.presentation gen) (check D₀.presentation gen)
      (PrefixFilter D₀ G₀ i) T ∧
      BaseChange (extension P g) (extension D₀.presentation gen) j ∧
      (∀ x, j (check P g x) = check D₀.presentation gen x) ∧
      (∀ x, j (g.name x) = evaluate (extension D₀.presentation gen) T (check D₀.presentation gen x)) := by
  have bc := ground_change D₀.presentation gen
  obtain ⟨H,inside⟩ := filter_inside D₀.presentation gen
  obtain ⟨T,k⟩ := prefix_object gen i P bc (H₁:=H) inside
  obtain ⟨j,l,c,e⟩ := evaluation_lift P g bc k
  exact ⟨T,j,k,l,c,e⟩

theorem coordinate_object (gen : Generic D₀.order G₀) (mi : V.mem i J)
    (P : Presentation (D₀.stages i).forcing)
    (g : Generic (D₀.stages i).forcing (PrefixFilter D₀ G₀ i))
    (bc : BaseChange V W ι) (inside : ContainsFilter V W ι G₀ H₁)
    {j : (extension P g).obj → W.obj} (pc : BaseChange (extension P g) W j)
    (ev : ∀ x, j (g.name x) = evaluate W T₁ (ι x)) :
    ∃ U, ContainsFilter (extension P g) W j (CoordinateFilter D₀ G₀ i g) U := by
  let M := extension P g
  let a := g.name (D₀.stages i).carrier
  let e := g.name (D₀.stages i).relation
  obtain ⟨U,rd⟩ := W.cut (j a) (push H₁ (push (ι i) (push T₁ (W.env (j e)))))
    (fun z => ∃ p x v, W.mem p (z 1) ∧ W.atPair p (z 2) x ∧
      Valued W (z 3) x v ∧ W.atPair (z 4) v (z 0))
    (by unfold Valued ValuationTable; sets16410)
  refine ⟨U,?_⟩
  intro z
  constructor
  · intro mz
    obtain ⟨ma,p,x,v,mp,px,vx,b⟩ := (rd _).mp mz
    obtain ⟨q,mq,rfl⟩ := (inside _).mp mp
    obtain ⟨w,mw,rfl⟩ := (pc.members _ _).mp ma
    obtain ⟨k,y,t,ik,rfl⟩ := bc.entry (x:=q) px
    have ki := bc.inject ik
    subst k
    have sp : Supported V J q := (gen.valid _ mq).1.1
    have eq : j (g.name (V.app q i)) = v := by
      rw [sp.eval t,ev]
      exact (evaluated _ _ _).unique vx
    refine ⟨w,⟨q,mq,⟨y,t⟩,(edge_equiv M e _ w).mpr ?_⟩,rfl⟩
    exact (pc.edge _ _ _).mp (eq.symm ▸ b)
  rintro ⟨w,⟨p,mp,dom,edge⟩,rfl⟩
  have sp : Supported V J p := (gen.valid _ mp).1.1
  obtain ⟨_,_,_,_,_,_,car,ed⟩ := D₀.meanings _ mi _ g
  have mw := (car _).mpr ((ed _ _).mp edge).2.1
  have b := (pc.edge _ _ _).mpr ((edge_equiv M e _ w).mp edge)
  refine (rd _).mpr ⟨(pc.mem _ _).mpr mw,_,_,_,(inside.read bc _).mpr mp,
    (bc.edge _ _ _).mpr (sp.at dom),evaluated _ _ _,?_⟩
  exact (ev (V.app p i)) ▸ b

end
end IU11121.Spectra.FreshRows
