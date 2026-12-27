import Nonshortening16410
import PullCuts16410

/-! Free signed pseudometric amalgamation on the literal union. Both arms
are embedded on words, even when the distance between generators is zero.
The resulting graph has exactly the intended rational-test domain. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {A C D E d e : M.obj}

theorem trim_graph (U : GroupCode M) (J : M.obj) :
    ∃ K, ExactDomain U K ∧ ∀ x y, M.mem x U.carrier → M.mem y U.carrier →
      ∀ q : Radius M, q.small K x y ↔ q.small J x y := by
  obtain ⟨r,R⟩ := M.relate U.carrier U.carrier (M.env U.id) (fun s => s 0 = s 1) (by sets16410)
  change M.Rel U.carrier U.carrier r (fun x y => x = y) at R
  obtain ⟨f,F,p⟩ := select R (fun x hx => ⟨x,hx,rfl⟩)
  obtain ⟨K,H,read⟩ := pull_graph (U := U) (G := U) J F
  refine ⟨K,H,?_⟩
  intro x y hx hy q
  rw [read _ _ hx hy,← p _ hx,← p _ hy]

theorem signed_amalgam_full (Base : SignedGroupChart M A) (L : SignedGroupChart M C)
    (R : SignedGroupChart M D) (U : SignedGroupChart M E)
    (meet : ∀ a, M.mem a A ↔ M.mem a C ∧ M.mem a D)
    (join : ∀ a, M.mem a E ↔ M.mem a C ∨ M.mem a D)
    (DL : MetricCuts L.group d) (DR : MetricCuts R.group e)
    (agree : ∀ x y, M.mem x Base.group.carrier → M.mem y Base.group.carrier →
      ∀ q : Radius M, q.small d x y ↔ q.small e x y) :
    ∃ K Q B p v f g, ExactDomain U.group K ∧ MetricCuts U.group K ∧
      LiteralInclusion Base.group L.group p ∧ LiteralInclusion Base.group R.group v ∧
      LiteralInclusion L.group U.group f ∧ LiteralInclusion R.group U.group g ∧
      CommonImage Base.group p v f g ∧
      (∀ x y, M.mem x L.group.carrier → M.mem y R.group.carrier → ∀ q : Radius M,
        q.small B x y ↔ Witness M Base.group.carrier d e p v x y q) ∧
      PairGraph U.group Q L.group.carrier R.group.carrier f g d e B K ∧
      PairGraph U.group Q L.group.carrier R.group.carrier f g d e M.empty K ∧
      (∀ x y, M.mem x L.group.carrier → M.mem y L.group.carrier → ∀ q : Radius M,
        q.small K x y ↔ q.small d x y) ∧
      (∀ x y, M.mem x R.group.carrier → M.mem y R.group.carrier → ∀ q : Radius M,
        q.small K x y ↔ q.small e x y) := by
  have ac : M.sub A C := fun a ha => ((meet a).mp ha).1
  have ad : M.sub A D := fun a ha => ((meet a).mp ha).2
  have ce : M.sub C E := fun a ha => (join a).mpr (.inl ha)
  have de : M.sub D E := fun a ha => (join a).mpr (.inr ha)
  obtain ⟨p,mp,rp⟩ := signed_chart_inclusion Base L ac
  obtain ⟨v,mv,rv⟩ := signed_chart_inclusion Base R ad
  obtain ⟨f,mf,rf⟩ := signed_chart_inclusion L U ce
  obtain ⟨g,mg,rg⟩ := signed_chart_inclusion R U de
  have JL : LiteralInclusion Base.group L.group p := ⟨mp,rp⟩
  have JR : LiteralInclusion Base.group R.group v := ⟨mv,rv⟩
  have IL : LiteralInclusion L.group U.group f := ⟨mf,rf⟩
  have IR : LiteralInclusion R.group U.group g := ⟨mg,rg⟩
  have same : Agrees M Base.group.carrier d e p v := by
    intro x y hx hy q
    rw [rp _ hx,rp _ hy,rv _ hx,rv _ hy]
    exact agree _ _ hx hy q
  have square : CommonImage Base.group p v f g := by
    intro x hx
    rw [rp _ hx,rv _ hx,rf _ (JL.sub _ hx),rg _ (JR.sub _ hx)]
  obtain ⟨B,Q,J,G,H,P,W,leL,leR⟩ :=
    signed_graev_cut Base L R U (fun a => (join a).mp) JL JR IL IR DL DR same
  obtain ⟨geL,geR⟩ := signed_nonshortening Base L R U ac ad ce de (fun a b c => (meet a).mpr ⟨b,c⟩)
    JL JR IL IR DL DR same W G
  obtain ⟨K,domain,read⟩ := trim_graph U.group J
  refine ⟨K,Q,B,p,v,f,g,domain,metric_cuts_congr G read,JL,JR,IL,IR,square,H,
    ⟨P.product,fun _ _ hx hy q => (read _ _ hx hy q).trans (P.read _ _ hx hy q)⟩,
    ⟨W.product,fun _ _ hx hy q => (read _ _ hx hy q).trans (W.read _ _ hx hy q)⟩,?_,?_⟩
  · exact fun x y hx hy q => (read _ _ (IL.sub _ hx) (IL.sub _ hy) q).trans
      ⟨geL _ _ hx hy q,leL _ _ hx hy q⟩
  exact fun x y hx hy q => (read _ _ (IR.sub _ hx) (IR.sub _ hy) q).trans
      ⟨geR _ _ hx hy q,leR _ _ hx hy q⟩

theorem signed_amalgam (L : SignedGroupChart M C) (R : SignedGroupChart M D) (U : SignedGroupChart M E)
    (join : ∀ a, M.mem a E ↔ M.mem a C ∨ M.mem a D)
    (DL : MetricCuts L.group d) (DR : MetricCuts R.group e)
    (agree : ∀ x y, M.mem x L.group.carrier → M.mem x R.group.carrier →
      M.mem y L.group.carrier → M.mem y R.group.carrier →
      ∀ q : Radius M, q.small d x y ↔ q.small e x y) :
    ∃ K, ExactDomain U.group K ∧ MetricCuts U.group K ∧
      (∀ x y, M.mem x L.group.carrier → M.mem y L.group.carrier → ∀ q : Radius M,
        q.small K x y ↔ q.small d x y) ∧
      (∀ x y, M.mem x R.group.carrier → M.mem y R.group.carrier → ∀ q : Radius M,
        q.small K x y ↔ q.small e x y) := by
  obtain ⟨A,meet⟩ := M.cut C (M.env D) (fun s => M.mem (s 0) (s 1)) (by sets16410)
  change ∀ x, M.mem x A ↔ M.mem x C ∧ M.mem x D at meet
  obtain ⟨Base⟩ := signed_chart_exists A
  obtain ⟨_,mp,rp⟩ := signed_chart_inclusion Base L (fun a ha => ((meet a).mp ha).1)
  obtain ⟨_,mv,rv⟩ := signed_chart_inclusion Base R (fun a ha => ((meet a).mp ha).2)
  have il := (LiteralInclusion.mk mp rp).sub
  have ir := (LiteralInclusion.mk mv rv).sub
  obtain ⟨K,_,_,_,_,_,_,typed,metric,_,_,_,_,_,_,_,_,restrictions⟩ :=
    signed_amalgam_full Base L R U meet join DL DR
      (fun _ _ x y => agree _ _ (il _ x) (ir _ x) (il _ y) (ir _ y))
  exact ⟨K,typed,metric,restrictions⟩
end IU16410.DouchaMixed
