import IU844MinPlay
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c Y q τ A D T S B code H h P g E : M}
set_option maxHeartbeats 9200000

def Protected (w c D T S code B : M) : Prop :=
  ∀ n i s a K, App D n i → Maps s i w → App code s a → App B a K →
    Protects w c D T S n s K

theorem Protects.demand {n i s a K : M} (pr : Protects w c D T S n s K)
    (zf : ZF M) (hi : App D n i) (cs : App code s a)
    (bank : App B a K) (mh : Maps h w w) (aw : a ∈ᵐ w) :
    ∃ k, k ∈ᵐ w ∧ Demand w c D T S code B h i s k := by
  obtain ⟨m,hm⟩ := mh.1.total aw
  obtain ⟨V,hv⟩ := zf.hull c K m
  obtain ⟨k,hk,el⟩ := pr m V (mh.2 a m aw hm) hv
  exact ⟨k,hk,n,a,K,m,V,hi,cs,bank,hm,hv,el⟩

theorem PrefixCodes.rounds {p indices : M} (pc : PrefixCodes w code p indices)
    (zf : ZF M) (hw : Omega w) (hd : DoubleRun w D) (inj : InjectiveGraph code) :
    ∃ f, Maps f w w ∧ InjectiveGraph f ∧
      ∀ n a, App f n a → ∃ i s, App D n i ∧ Maps s i w ∧ PrefixEq s p i ∧ App code s a := by
  let R := fun n a => ∃ i, App D n i ∧ App indices i a
  have dr : Internal₂ R := by
    intro α x y hx hy
    unfold R
    inside
  have tot : ∀ n, n ∈ᵐ w → ∃! a, R n a := by
    intro n hn
    obtain ⟨i,hi⟩ := hd.1.1.total hn
    obtain ⟨a,ha⟩ := pc.1.1.total (hd.1.2 n i hn hi)
    refine ⟨a,⟨i,hi,ha⟩,?_⟩
    rintro b ⟨j,hj,hb⟩
    obtain rfl := hd.1.1.unique hi hj
    exact pc.1.1.unique hb ha
  obtain ⟨f,hf,rep⟩ := zf.graphOf R w dr tot
  refine ⟨f,⟨hf,?_⟩,?_,?_⟩
  · intro n a _ app
    obtain ⟨_,i,_,ha⟩ := (rep n a).1 app
    exact pc.1.2 i a (pc.1.1.domain ha) ha
  · intro n m a ap aq
    obtain ⟨_,i,hi,ha⟩ := (rep n a).1 ap
    obtain ⟨_,j,hj,hb⟩ := (rep m a).1 aq
    obtain rfl := pc.distinct zf inj i j a ha hb
    exact hd.injective zf hw n m i hi hj
  · intro n a app
    obtain ⟨_,i,hi,ha⟩ := (rep n a).1 app
    obtain ⟨s,ms,eq,cs⟩ := pc.2 i a ha
    exact ⟨i,s,hi,ms,eq,cs⟩

/-- The final contradiction against II, using the actual assigned internal bank and
the actual eventual bound on its least-separation read. -/
theorem Protected.defeats (pr : Protected w c D T S code B)
    (zf : ZF M) (hw : Omega w) (hq : Maps q c Y) (ht : FullLaw w Y τ)
    (hd : DoubleRun w D) (tb : LotteryTable w c T)
    (pay : LotteryPayoff w c q τ D T A)
    (hh : Histories w H) (mc : Maps code H w) (inj : InjectiveGraph code)
    (bank : Bank w c q τ B) (dom : Outside w c B P) (read : ReadsAll w B P g)
    (mh : Maps h w w) (ex : Exceptional w P g h E) (ne : Small q τ E) :
    ¬ Wins w A S False := by
  intro win
  obtain ⟨p,mp,follows,move⟩ := win.counterplay zf hw (FO.demand w c D T S code B h)
  obtain ⟨indices,pc⟩ := zf.prefixCodes hw mp hh mc
  obtain ⟨f,mf,inf',info⟩ := pc.rounds zf hw hd inj
  obtain ⟨out,op⟩ := tb.outcomes zf hw hd mp
  have sel : SelectedHulls w c B h f out := by
    refine ⟨op.1,?_⟩
    intro n a K m V na ak am nv
    obtain ⟨i,s,hi,ms,eq,cs⟩ := info n a na
    have aw := mf.2 n a (mf.1.domain na) na
    have iw := hd.1.2 n i (hd.1.1.domain hi) hi
    obtain ⟨k,hk⟩ := mp.1.total iw
    have existsMove := (pr n i s a K hi ms cs ak).demand zf hi cs ak mh aw
    obtain ⟨n',a',K',m',V',hn',ca',bk',hm',hull,el⟩ :=
      move i s k iw (hd.even zf hw hi) ms eq hk existsMove
    obtain rfl := hd.injective zf hw n n' i hi hn'
    obtain rfl := mc.1.unique cs ca'
    obtain rfl := bank.1.unique ak bk'
    obtain rfl := mh.1.unique am hm'
    have hround := el.actual zf hw hd follows mp hi eq hk
    obtain rfl := (op.2 n V nv).unique hround zf hw hd mp tb
    exact hull
  obtain ⟨L,lim⟩ := zf.limsup w c out
  have small := sel.small zf hw hq ht bank dom read mh ex ne mf inf' lim
  exact (win.2 p mp follows).1 ((pay p).2 ⟨mp,out,L,op,lim,small⟩)

end IU844
