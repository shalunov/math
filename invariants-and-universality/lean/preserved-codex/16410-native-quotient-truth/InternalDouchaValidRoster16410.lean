import InternalDouchaPseudometric16410

/-! The same-model stage roster can be cut to actual group codes and
valid faithful rational metric diagrams by first-order separation. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000

namespace IU16410.DouchaRoster
open ZFCModel
open SINMetric (product_mem)
variable {M : ZFCModel.{0}}

private theorem carry_tests {G H : GroupCode M} {f t d e : M.obj}
    (B : BiMetric G t d) (hf : Hom G H f) (onto : M.Onto f G.carrier H.carrier)
    (read : ∀ x y, M.mem x G.carrier → M.mem y G.carrier → ∀ q : Radius M,
      (q.small d x y ↔ q.small e (M.app f x) (M.app f y))) :
    RawBiPseudo M H.carrier H.mul e M.omega M.empty M.one ∧
      CutSeparates M H.carrier e M.omega M.empty M.one := by
  obtain ⟨⟨fin,up,round,diag,symm,tri,l,r⟩,sep⟩ := raw_of_bimetric B
  have move (x y) (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) {a b : M.obj}
      (p : IsRadius M M.omega M.empty a b) :
      CutTest M d x y a b ↔ CutTest M e (M.app f x) (M.app f y) a b :=
    (cut_test_iff (actual_radius p) _ _ _).trans ((read _ _ hx hy (actual_radius p)).trans
      (cut_test_iff (actual_radius p) _ _ _).symm)
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro x y hx hy
    obtain ⟨u,hu,rfl⟩ := onto _ hx
    obtain ⟨v,hv,rfl⟩ := onto _ hy
    obtain ⟨a,b,p,q⟩ := fin _ _ hu hv
    exact ⟨a,b,p,(move _ _ hu hv p).mp q⟩
  · intro x y a b c t hx hy p q le hit
    obtain ⟨u,hu,rfl⟩ := onto _ hx
    obtain ⟨v,hv,rfl⟩ := onto _ hy
    exact (move _ _ hu hv q).mp (up _ _ _ _ _ _ hu hv p q le ((move _ _ hu hv p).mpr hit))
  · intro x y a b hx hy p hit
    obtain ⟨u,hu,rfl⟩ := onto _ hx
    obtain ⟨v,hv,rfl⟩ := onto _ hy
    obtain ⟨c,d',q,lt,nl,new⟩ := round _ _ _ _ hu hv p ((move _ _ hu hv p).mpr hit)
    exact ⟨c,d',q,lt,nl,(move _ _ hu hv q).mp new⟩
  · intro x a b hx p
    obtain ⟨u,hu,rfl⟩ := onto _ hx
    exact (move _ _ hu hu p).mp (diag _ _ _ hu p)
  · intro x y a b hx hy p hit
    obtain ⟨u,hu,rfl⟩ := onto _ hx
    obtain ⟨v,hv,rfl⟩ := onto _ hy
    exact (move _ _ hv hu p).mp (symm _ _ _ _ hu hv p ((move _ _ hu hv p).mpr hit))
  · intro x y z a b c d' e' f' hx hy hz p q s add e0 e1
    obtain ⟨u,hu,rfl⟩ := onto _ hx
    obtain ⟨v,hv,rfl⟩ := onto _ hy
    obtain ⟨w,hw,rfl⟩ := onto _ hz
    exact (move _ _ hu hw s).mp (tri _ _ _ _ _ _ _ _ _ hu hv hw p q s add
      ((move _ _ hu hv p).mpr e0) ((move _ _ hv hw q).mpr e1))
  · intro a x y u v c d' ha hx hy left right s
    obtain ⟨a',ha',rfl⟩ := onto _ ha
    obtain ⟨x',hx',rfl⟩ := onto _ hx
    obtain ⟨y',hy',rfl⟩ := onto _ hy
    have up := (hf.2.2 _ _ ha' hx').trans ((mul_values_iff H ha hx).mp left)
    have vp := (hf.2.2 _ _ ha' hy').trans ((mul_values_iff H ha hy).mp right)
    rw [← up,← vp]
    exact (move _ _ hx' hy' s).symm.trans ((l _ _ _ _ _ _ _ ha' hx' hy'
      ((mul_values_iff G ha' hx').mpr rfl) ((mul_values_iff G ha' hy').mpr rfl) s).trans
      (move _ _ (product_mem G ha' hx') (product_mem G ha' hy') s))
  · intro a x y u v c d' ha hx hy left right s
    obtain ⟨a',ha',rfl⟩ := onto _ ha
    obtain ⟨x',hx',rfl⟩ := onto _ hx
    obtain ⟨y',hy',rfl⟩ := onto _ hy
    have up := (hf.2.2 _ _ hx' ha').trans ((mul_values_iff H hx ha).mp left)
    have vp := (hf.2.2 _ _ hy' ha').trans ((mul_values_iff H hy ha).mp right)
    rw [← up,← vp]
    exact (move _ _ hx' hy' s).symm.trans ((r _ _ _ _ _ _ _ ha' hx' hy'
      ((mul_values_iff G hx' ha').mpr rfl) ((mul_values_iff G hy' ha').mpr rfl) s).trans
      (move _ _ (product_mem G hx' ha') (product_mem G hy' ha') s))
  · intro x y hx hy ne
    obtain ⟨u,hu,rfl⟩ := onto _ hx
    obtain ⟨v,hv,rfl⟩ := onto _ hy
    obtain ⟨a,b,c,d',p,q,add,no⟩ := sep _ _ hu hv (fun eq => ne (congrArg (M.app f) eq))
    exact ⟨a,b,c,d',p,q,add,fun hit => no ((move _ _ hu hv q).mpr hit)⟩

private def DiagramEq (M : ZFCModel.{0}) (t A m e i d : M.obj) : Prop :=
  ∃ p q r, p = M.ordered i d ∧ q = M.ordered e p ∧ r = M.ordered m q ∧ t = M.ordered A r

private theorem dDiagramEq (M : ZFCModel.{0}) (t A m e i d : Nat) :
    M.D (fun S => DiagramEq M (S t) (S A) (S m) (S e) (S i) (S d)) := by
  unfold DiagramEq
  sets16410

private theorem diagram_eq (M : ZFCModel.{0}) (t A m e i d : M.obj) :
    DiagramEq M t A m e i d ↔ t = Diagram M A m e i d :=
  ⟨fun ⟨_,_,_,rfl,rfl,rfl,p⟩ => p,fun e => ⟨_,_,_,rfl,rfl,rfl,e⟩⟩

def ValidMetricDiagram (M : ZFCModel.{0}) (t omega ep one : M.obj) : Prop :=
  ∃ A m e i d, DiagramEq M t A m e i d ∧ GroupTable M A m e i ∧
    RawBiPseudo M A m d omega ep one ∧ CutSeparates M A d omega ep one

theorem dValidMetricDiagram (M : ZFCModel.{0}) (t omega ep one : Nat) :
    M.D (fun s => ValidMetricDiagram M (s t) (s omega) (s ep) (s one)) := by
  unfold ValidMetricDiagram
  apply D.some
  apply D.some
  apply D.some
  apply D.some
  apply D.some
  exact (dDiagramEq M (t+5) 4 3 2 1 0).both ((dGroupTable M 4 3 2 1).both
    ((dRawBiPseudo M 4 3 0 (omega+5) (ep+5) (one+5)).both
      (dCutSeparates M 4 0 (omega+5) (ep+5) (one+5))))

/-- The roster consists only of true group diagrams with separated
bi-invariant rational cuts and covers every actual small input group.
It does not assert a common amalgamated host or a new topology. -/
theorem valid_metric_roster (gch : M.GCH) {k : M.obj}
    (hk : M.InfiniteCard k) (small : M.mem k M.K) :
    ∃ R c, M.mem c M.K ∧ M.AtMost R c ∧
      (∀ p, M.mem p R → ∃ (G : GroupCode M) (d : M.obj),
        p = Diagram M G.carrier G.mul G.id G.inv d ∧
        RawBiPseudo M G.carrier G.mul d M.omega M.empty M.one ∧
        CutSeparates M G.carrier d M.omega M.empty M.one) ∧
      ∀ (G : GroupCode M) (t d : M.obj), BiMetric G t d → M.AtMost G.carrier k →
        ∃ (H : GroupCode M) (f e : M.obj), M.mem (Diagram M H.carrier H.mul H.id H.inv e) R ∧
          Embedding G H f ∧ M.Onto f G.carrier H.carrier ∧
          ∀ x y, M.mem x G.carrier → M.mem y G.carrier → ∀ q : Radius M,
            (q.small d x y ↔ q.small e (M.app f x) (M.app f y)) := by
  obtain ⟨S,c,cK,cap,all⟩ := metric_roster_covers_small gch hk small
  obtain ⟨R,hR⟩ := M.cut S (push M.omega (push M.empty (M.env M.one)))
    (fun s => ValidMetricDiagram M (s 0) (s 1) (s 2) (s 3)) (dValidMetricDiagram M 0 1 2 3)
  change ∀ p, M.mem p R ↔ M.mem p S ∧ ValidMetricDiagram M p M.omega M.empty M.one at hR
  refine ⟨R,c,cK,ZFCModel.trans (sub_bound (fun p hp => ((hR p).mp hp).1)) cap,?_,?_⟩
  · intro p hp
    obtain ⟨_,A,m,e,i,d,eq,grp,ps,sep⟩ := (hR p).mp hp
    obtain ⟨G,ga,gm,ge,gi⟩ := group_code_of grp
    refine ⟨G,d,?_,?_,?_⟩
    · rw [ga,gm,ge,gi]
      exact (diagram_eq M _ _ _ _ _ _).mp eq
    · rwa [ga,gm]
    · rwa [ga]
  · intro G s d b met
    obtain ⟨H,f,e,h,emb,onto,read⟩ := all G s d met
    have ⟨pseudo,sep⟩ := carry_tests b emb.1 onto read
    exact ⟨H,f,e,(hR _).mpr ⟨h,H.carrier,H.mul,H.id,H.inv,e,
      (diagram_eq M _ _ _ _ _ _).mpr rfl,group_table_of H,pseudo,sep⟩,emb,onto,read⟩

end IU16410.DouchaRoster

#print axioms IU16410.DouchaRoster.dValidMetricDiagram
#print axioms IU16410.DouchaRoster.valid_metric_roster
