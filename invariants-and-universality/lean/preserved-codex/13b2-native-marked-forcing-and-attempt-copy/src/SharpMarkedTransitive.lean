import SharpAtomicRootTruth
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 11000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {Par U W : V.obj}

theorem sharp_marked_def_base_only_subsets (step : sharpMarkedDefBase V Par U W) :
    ∀ y, V.mem y W → V.sub y U := by
  rcases step with ⟨rfl,rfl⟩|⟨_,w⟩
  · intro y hy x hx
    have e := ((V.laws.pair_spec _ _ _).mp hy).elim id id
    rw [e] at hx
    exact hx
  · unfold sharpLiteralMarkedDef at w
    obtain ⟨p,c,el,er,ml,mr,mk,fl,fr,bdy,syn,dec⟩ := w
    unfold sharpDecodedDef at dec
    obtain ⟨E,D,Rank,A,L,R,Q,H,Entry,S,T,env,nodes,rank,children,atom,quant,left,right,body,input,eval,entrydef,terminal,final⟩ := dec
    intro y hy x hx
    obtain ⟨i,hi,read⟩ := (final y).mp hy
    obtain ⟨u,rd⟩ := (read x).mp hx
    exact u


theorem sharp_marked_def_base_contains_transitive
    (step : sharpMarkedDefBase V Par U W) (t : V.isTrans U) : V.sub U W := by
  rcases step with ⟨rfl,rfl⟩|⟨_,w⟩
  · exact fun x h => (V.laws.empty_spec x h).elim
  · exact sharp_marked_def_contains_transitive w t

private def goodStage (V : ZFCModel.{0}) (F i : V.obj) : Prop :=
  ∀ x, V.atPair F i x → V.isTrans x ∧
    (∀ b y, V.mem b i → V.atPair F b y → V.sub y x)

theorem sharp_marked_stages_good {a F Par : V.obj} (oa : V.Ordinal a)
    (hf : relativeHistory V (sharpMarkedDefBase V Par) a F) :
    ∀ i x, V.atPair F i x → V.isTrans x ∧
      (∀ b y, V.mem b i → V.atPair F b y → V.sub y x) := by
  obtain ⟨_,Ran,rfl,m,rule⟩ := hf
  have os := sharp_succ_ordinal oa
  obtain ⟨B,hB⟩ := V.cut (V.succ a) (V.env F)
    (fun s => ¬ goodStage V (s 1) (s 0))
    (by unfold goodStage Sets.isTrans Sets.sub; int16410)
  change ∀ i, V.mem i B ↔ V.mem i (V.succ a) ∧ ¬ goodStage V F i at hB
  intro i x e
  apply Classical.byContradiction
  intro bad
  have ib := (hB _).mpr ⟨(pair_domain m e).1,fun hg => bad (hg _ e)⟩
  obtain ⟨n,hn,min⟩ := V.laws.foundation B (nonempty_set ib)
  obtain ⟨hnA,fail⟩ := (hB n).mp hn
  have good (i : V.obj) (h : V.mem i n) : goodStage V F i :=
    Classical.byContradiction fun no => min i h ((hB _).mpr ⟨os.1 _ hnA _ h,no⟩)
  apply fail
  intro z ez
  have rr := rule _ _ ez
  by_cases succ : ∃ b, V.mem b n ∧ n = V.succ b
  · obtain ⟨b,hb,be⟩ := succ
    have hbA := os.1 _ hnA _ hb
    have pred := (m.2 _ hbA).2
    have step := rr.1 _ _ hb be pred
    obtain ⟨trans,inc⟩ := good b hb _ pred
    have keep := sharp_marked_def_base_contains_transitive step trans
    have parts := sharp_marked_def_base_only_subsets step
    constructor
    · intro y hy x hx
      exact keep x (parts _ hy _ hx)
    · intro i y hi ey
      have su : V.sub y (V.app F b) := by
        rcases (V.mem_succ _ _).mp (be ▸ hi) with ii|rfl
        · exact inc i y ii ey
        · have eq := (map_at m ey).symm
          exact eq ▸ fun _ h => h
      exact fun q hq => keep _ (su _ hq)
  · have ss := rr.2 succ
    constructor
    · intro y hy x hx
      obtain ⟨b,v,hb,ev,hyv⟩ := (ss y).mp hy
      have hv := (good _ hb _ ev).1
      exact (ss x).mpr ⟨b,v,hb,ev,hv _ hyv _ hx⟩
    · intro b y hb ey x hx
      exact (ss x).mpr ⟨b,y,hb,ey,hx⟩


theorem sharp_literal_constructible_transitive (V : ZFCModel.{0}) (Par : V.obj) :
    ∀ x y, sharpLiteralConstructible V Par x → V.mem y x → sharpLiteralConstructible V Par y := by
  rintro x y ⟨a,z,oa,⟨F,fh,ed⟩,xz⟩ yx
  exact ⟨a,z,oa,⟨F,fh,ed⟩,(sharp_marked_stages_good oa fh _ _ ed).1 _ xz _ yx⟩

end IU13B2.Dyadic.InternalTree.Loom
