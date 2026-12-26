import IU844Endpoint
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w b q τ D F r t s p i j n k x d m H code z a : M}
set_option maxHeartbeats 21000000
set_option maxRecDepth 6400

theorem ZF.succSub (zf : ZF M) (hw : Omega w) (nw : n ∈ᵐ w)
    (si : Succ i j) (hin : i ∈ᵐ n) : Sub j n :=
  fun k h => ((si k).1 h).elim (zf.transitiveNat hw nw i hin k) (fun x => x.symm ▸ hin)

theorem DoubleRun.grows (hd : DoubleRun w D) (zf : ZF M) (hw : Omega w)
    (di : App D i j) (ne : ¬ EmptySet i) : i ∈ᵐ j := by
  have iw := hd.1.1.domain di
  have h : ∀ a, a ∈ᵐ w → ∀ u, App D a u → Sub a u := by
    refine zf.inductionOn hw (fun a => ∀ u, App D a u → Sub a u) ?_
      (fun _ e _ _ l hl => absurd hl (e l)) ?_
    · unfold Sub
      inside
    · intro a l aw sa prev y dy
      obtain ⟨u,du⟩ := hd.1.1.total aw
      obtain ⟨p,q,sp,sq,dq⟩ := hd.2.2 a l u aw sa du
      obtain rfl := hd.1.1.unique dy dq
      refine Sub.trans (b := p) ?_ sq.sub
      intro k hk
      rcases (sa k).1 hk with ka|rfl
      · exact sp.sub k (prev u du k ka)
      · exact (sp k).2 ((zf.natLE hw aw (hd.1.2 k u aw du)).1 (prev u du))
  rcases (zf.naturalCases hw iw).resolve_left ne with ⟨a,aw,sa⟩
  obtain ⟨u,du⟩ := hd.1.1.total aw
  obtain ⟨p,y,sp,sy,dy⟩ := hd.2.2 a i u aw sa du
  obtain rfl := hd.1.1.unique di dy
  have ap : a ∈ᵐ p := (sp a).2 ((zf.natLE hw aw (hd.1.2 a u aw du)).1 (h a aw u du))
  exact (sy i).2 (zf.succBelow hw (zf.smem hw (hd.1.2 a u aw du) sp) sa ap)

theorem PairCode.grows (p : PairCode w D a i j) (zf : ZF M) (hw : Omega w)
    (hd : DoubleRun w D) (iw : i ∈ᵐ w) : i ∈ᵐ j := by
  let P := fun i => ∀ j, PairCode w D a i j → i ∈ᵐ j
  have dp : PredD (fun v : Fin 1 → M => P (v 0)) := by
    unfold P
    repeat' first | apply FO.pairCode | in_step
  refine zf.inductionOn hw P dp ?_ ?_ i iw j p
  · intro x ex y h
    obtain ⟨d,dd,sd⟩ := h.zero ex
    exact (sd x).2 (zf.zeroBelow hw ex (hd.1.2 a d (hd.1.1.domain dd) dd))
  · intro x l xw sl prev y h
    obtain ⟨u,pu,du⟩ := h.prev zf hw xw sl
    have uy := hd.grows zf hw du (pu.notZero zf hw hd xw)
    exact (zf.natLE hw (zf.smem hw xw sl) pu.value).1 (zf.succSub hw pu.value sl (prev u pu)) |>.elim (fun h => zf.transitiveNat hw (hd.1.2 u y pu.value du) u uy _ h) (fun h => h.symm ▸ uy)

def Node (w D z n r i : M) : Prop :=
  ∃ s, Numbered w D z n s i ∧ PrefixEq s r n

theorem FO.node (w D z : M) : Internal₃ (Node w D z) := by
  intro α n r i hn hr hi
  unfold Node
  repeat' first | apply FO.numbered | apply FO.pref | in_step

theorem Node.near (p : Node w D z n r i) (eq : PrefixEq r t n) : Node w D z n t i := by
  obtain ⟨s,hs,sr⟩ := p
  exact ⟨s,hs,sr.trans eq⟩

theorem Node.index (p : Node w D z n r i) : i ∈ᵐ w := p.choose_spec.1.2.value

theorem Node.ident (p : Node w D z n r i) (q : Node w D z m t i)
    (zf : ZF M) (hw : Omega w) (hd : DoubleRun w D) (hz : EmptySet z)
    (nw : n ∈ᵐ w) (mw : m ∈ᵐ w) : n = m ∧ PrefixEq r t n := by
  obtain ⟨s,hs,sr⟩ := p
  obtain ⟨u,hu,ut⟩ := q
  obtain rfl := hs.inj hu zf hw hd hz nw mw
  obtain rfl := zf.extSub (hs.1.1.sameDomain hu.1.1) (hu.1.1.sameDomain hs.1.1)
  exact ⟨rfl,sr.symm.trans ut⟩

theorem Maps.node (mr : Maps r w w) (zf : ZF M) (hw : Omega w) (hd : DoubleRun w D)
    (hz : EmptySet z) (nw : n ∈ᵐ w) : ∃! i, Node w D z n r i := by
  obtain ⟨s,ms,sr⟩ := zf.initial mr (zf.natSub hw nw)
  obtain ⟨i,hi,un⟩ := ms.numbered zf hw hd hz nw
  refine ⟨i,⟨s,hi,sr⟩,?_⟩
  rintro j ⟨t,ht,tr⟩
  obtain rfl := zf.graph_ext ms.1 ht.1.1 (sr.trans tr.symm)
  exact un j ht

theorem Node.parent (p : Node w D z m r i) (zf : ZF M) (hw : Omega w)
    (hd : DoubleRun w D) (nw : n ∈ᵐ w) (sm : Succ n m) :
    ∃ j, j ∈ᵐ i ∧ Node w D z n r j := by
  obtain ⟨s,⟨ms,it⟩,sr⟩ := p
  obtain ⟨t,mt,ts⟩ := zf.initial ms sm.sub
  obtain ⟨j,ij,push⟩ := it.prev zf hw nw sm
  obtain ⟨a,_,pc⟩ := push.read ms sm.mem
  refine ⟨j,pc.grows zf hw hd ij.value,t,⟨mt,?_⟩,ts.trans (sr.shorten sm.sub)⟩
  obtain ⟨l,u,sl,mu,uj,hz,step⟩ := ij
  obtain rfl := zf.succUnique sm sl
  refine ⟨m,u,sm,mu,uj,hz,?_⟩
  intro k d x y dm sd ux uy
  have kn : k ∈ᵐ n := by
    rcases (sm d).1 dm with dn|rfl
    · exact zf.transitiveNat hw nw d dn k sd.mem
    · exact sd.mem
  obtain ⟨b,sb,pb⟩ := (step k d x y dm sd ux uy).read ms (sm.sub k kn)
  exact ⟨b,.inl ((ts k kn b).2 sb),pb⟩

end IU844
