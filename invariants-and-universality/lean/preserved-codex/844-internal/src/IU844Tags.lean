import IU844Rare
/-! Sparse intervals. Interval i is the set of integers x for which i is
the first index with x < F(i). The repeated labels of i are binary words,
and a match at n requires the first n+1 bits. -/
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c b q τ B A g D F r t i j n k x d m H code coin : M}
set_option maxHeartbeats 22000000
set_option maxRecDepth 7600

def Cross (F i x : M) : Prop := ∃ e, App F i e ∧ x ∈ᵐ e
def Interval (F i x : M) : Prop := Cross F i x ∧ ∀ j, j ∈ᵐ i → ¬ Cross F j x

def Tagged (w D code i s : M) : Prop :=
  ∃ a u, App code s a ∧ u ∈ᵐ w ∧ PairCode w D a u i

def MatchAt (w D code i n r : M) : Prop :=
  ∃ s d, Tagged w D code i s ∧ Succ n d ∧ PrefixEq s r d

def MatchValue (w D code F r n x : M) : Prop :=
  ∃ i, Interval F i x ∧ MatchAt w D code i n r

theorem FO.cross {α : Type} {f i x : (α → M) → M} (hf : TermD f) (hi : TermD i) (hx : TermD x) :
    PredD (fun v => Cross (f v) (i v) (x v)) := by
  unfold Cross
  inside

theorem FO.interval : Internal₃ (Interval (M := M)) := by
  intro α f i x hf hi hx
  unfold Interval
  repeat' first | apply FO.cross | in_step

theorem FO.tagged (w D code : M) : Internal₂ (Tagged w D code) := by
  intro α i s hi hs
  unfold Tagged
  repeat' first | apply FO.pairCode | in_step

theorem FO.matchAt (w D code : M) : Internal₃ (MatchAt w D code) := by
  intro α i n r hi hn hr
  unfold MatchAt
  repeat' first | apply FO.tagged | apply FO.succ | apply FO.pref | in_step

theorem FO.matchValue (w D code : M) : Internal₄ (MatchValue w D code) := by
  intro α F r n x hf hr hn hx
  unfold MatchValue
  repeat' first | apply FO.interval | apply FO.matchAt | in_step

theorem Interval.unique (p : Interval F i x) (q : Interval F j x)
    (zf : ZF M) (hw : Omega w) (mf : Maps F w w) : i = j := by
  have iw := mf.1.domain p.1.choose_spec.1
  have jw := mf.1.domain q.1.choose_spec.1
  rcases zf.trichotomy hw iw jw with h|h|h
  · exact absurd p.1 (q.2 i h)
  · exact h
  · exact absurd q.1 (p.2 j h)

theorem Maps.interval (mf : Maps F w w) (zf : ZF M) (hw : Omega w)
    (up : ∀ i e, App F i e → i ∈ᵐ e) (hx : x ∈ᵐ w) :
    ∃ i, i ∈ᵐ w ∧ Interval F i x := by
  obtain ⟨S,hs⟩ := zf.sep (fun i => Cross F i x) w (by unfold Cross; inside)
  obtain ⟨e,ex⟩ := mf.1.total hx
  obtain ⟨i,hi,mi⟩ := zf.minimum hw (s := S) (fun i h => ((hs i).1 h).1)
    ⟨x,(hs x).2 ⟨hx,e,ex,up x e ex⟩⟩
  obtain ⟨iw,cr⟩ := (hs i).1 hi
  exact ⟨i,iw,cr,fun j ji h => zf.not_mem_self j
    (mi j ((hs j).2 ⟨zf.natSub hw iw j ji,h⟩) j ji)⟩

theorem Tagged.unique {s u : M} (p : Tagged w D code i s) (q : Tagged w D code i u)
    (zf : ZF M) (hw : Omega w) (hd : DoubleRun w D) (inj : InjectiveGraph code) : s = u := by
  obtain ⟨a,v,sa,vw,pa⟩ := p
  obtain ⟨d,l,ud,lw,pd⟩ := q
  obtain rfl := (pa.injective pd zf hw hd vw lw).1
  exact inj s u a sa ud

theorem DoubleRun.repeatTag {s : M} (hd : DoubleRun w D) (zf : ZF M) (hw : Omega w)
    (mc : Maps code H w) (sh : s ∈ᵐ H) (mw : m ∈ᵐ w) :
    ∃ i, i ∈ᵐ w ∧ Sub m i ∧ Tagged w D code i s := by
  obtain ⟨a,sa⟩ := mc.1.total sh
  have aw := mc.2 s a sh sa
  have dp : Internal₂ (PairCode w D a) :=
    fun hu hi => FO.pairCode w D (FO.const _) hu hi
  obtain ⟨f,gf,rep⟩ := zf.graphOf _ w dp (fun _ h => hd.pairTotal zf hw aw h)
  have mf : Maps f w w := ⟨gf,fun _ _ _ h => ((rep _ _).1 h).2.value⟩
  have inj : InjectiveGraph f := by
    intro i j k ik jk
    obtain ⟨iw,p⟩ := (rep i k).1 ik
    obtain ⟨jw,q⟩ := (rep j k).1 jk
    exact (p.injective q zf hw hd iw jw).2
  obtain ⟨j,jw,limit⟩ := inj.escape zf hw mf mw
  obtain ⟨i,ji⟩ := gf.total jw
  exact ⟨i,mf.2 j i jw ji,limit j i jw (.refl _) ji,a,j,sa,jw,((rep j i).1 ji).2⟩

theorem Maps.rareMatch (mf : Maps F w w) (zf : ZF M) (hw : Omega w)
    (hd : DoubleRun w D) (inj : InjectiveGraph code) (c : M) :
    Rare w c (fun n x r => MatchValue w D code F r n x) := by
  refine ⟨?_,?_,?_⟩
  · intro α n x r hn hx hr
    exact FO.matchValue w D code (FO.const F) hr hn hx
  · rintro n x r nw _ _ ⟨i,ii,s,d,tag,sd,eq⟩
    exact ⟨d,zf.smem hw nw sd,fun u _ ru => ⟨i,ii,s,d,tag,sd,eq.trans ru⟩⟩
  · rintro n d x r t _ sd _ _ _ ⟨i,ii,s,l,tag,sl,eq⟩ ⟨j,jj,u,m,tag',sm,eq'⟩
    obtain rfl := ii.unique jj zf hw mf
    obtain rfl := tag.unique tag' zf hw hd inj
    obtain rfl := zf.succUnique sd sl
    obtain rfl := zf.succUnique sd sm
    exact eq.symm.trans eq'

end IU844
