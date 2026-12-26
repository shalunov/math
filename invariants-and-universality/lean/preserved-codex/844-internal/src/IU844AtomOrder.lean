import IU844Atoms

namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c coin n b W m f g X Y H V a d : M}
set_option maxHeartbeats 24000000
set_option maxRecDepth 5800

theorem Fair.sameMass (hf : Fair w c coin) (zf : ZF M) (hw : Omega w)
    (cb : FuncSpace w b c) (tb : Two b) (hn : n ∈ᵐ w) (fs : FuncSpace n b W)
    (hm : m ∈ᵐ w) (mf : Maps f m W) (mg : Maps g m W)
    (if' : InjectiveGraph f) (ig : InjectiveGraph g)
    (hx : AtomUnion c n f m X) (hy : AtomUnion c n g m Y)
    (ca : App coin X a) (cd : App coin Y d) : a = d := by
  obtain ⟨E,be,law⟩ := hf.1.1
  let P := fun i => Sub i m → ∀ U V x y, AtomUnion c n f i U → AtomUnion c n g i V →
    App coin U x → App coin V y → x = y
  have dp : PredD (fun v : Fin 1 → M => P (v 0)) := by
    unfold P Sub
    repeat' first | apply FO.atomUnion | in_step
  refine zf.inductionOn hw P dp ?_ ?_ m hm (.refl _) X Y a d hx hy ca cd
  · intro z ez _ U V x y hu hv ax ay
    obtain rfl := zf.emptyUnique (hu.empty ez) (hv.empty ez)
    exact law.2.1.unique ax ay
  · intro i j _ sj ih sub U V x y hu hv ax ay
    obtain ⟨A,ha⟩ := zf.atoms c n f i
    obtain ⟨B,hb⟩ := zf.atoms c n g i
    obtain ⟨v,av⟩ := law.2.1.total (be.2.1 A (ha.openSet hn))
    obtain ⟨u,bu⟩ := law.2.1.total (be.2.1 B (hb.openSet hn))
    obtain rfl := ih (sj.sub.trans sub) A B v u ha hb av bu
    have im := sub i sj.mem
    obtain ⟨r,dr,pr⟩ := ha.add hu zf hw hf cb tb hn fs mf if' sj im av ax
    obtain ⟨s,ds,ps⟩ := hb.add hv zf hw hf cb tb hn fs mg ig sj im bu ay
    obtain rfl := dr.unique ds zf hw
    exact zf.ext x y fun i => (pr i).trans (ps i).symm

def ByWords (c n A H : M) : Prop :=
  ∀ r, r ∈ᵐ H ↔ r ∈ᵐ c ∧ ∃ s, s ∈ᵐ A ∧ PrefixEq s r n

theorem Fair.atomOrder (hf : Fair w c coin) (zf : ZF M) (hw : Omega w)
    (cb : FuncSpace w b c) (tb : Two b) (hn : n ∈ᵐ w) (fs : FuncSpace n b W)
    (xw : Sub X W) (yw : Sub Y W)
    (hx : ByWords c n X H) (hy : ByWords c n Y V) (inj : Injection X Y)
    (ca : App coin H a) (cd : App coin V d) : Sub a d := by
  obtain ⟨k,hk,_,ek⟩ := hf.wordEquip zf hw hn tb fs
  have fw : FiniteIn w W := ⟨k,hk,ek⟩
  obtain ⟨m,hm,f,⟨mf,onto⟩,if'⟩ := finiteBelow zf hw fw (xw.embeds zf)
  obtain ⟨j,mj,ij⟩ := inj
  obtain ⟨g,mg,comp⟩ := mf.compose mj zf
  have ig : InjectiveGraph g := by
    intro i l p ip lp
    obtain ⟨s,is'⟩ := mf.1.total (mg.1.domain ip)
    obtain ⟨t,lt⟩ := mf.1.total (mg.1.domain lp)
    obtain ⟨x,sx⟩ := mj.1.total (mf.2 _ _ (mf.1.domain is') is')
    obtain ⟨y,ty⟩ := mj.1.total (mf.2 _ _ (mf.1.domain lt) lt)
    obtain rfl := mg.1.unique ip (comp _ _ _ is' sx)
    obtain rfl := mg.1.unique lp (comp _ _ _ lt ty)
    obtain rfl := ij s t p sx ty
    exact if' i l s is' lt
  have ah : AtomUnion c n f m H := by
    intro r
    rw [hx r]
    refine and_congr_right (fun _ => ⟨?_,?_⟩)
    · rintro ⟨s,sx,e⟩
      obtain ⟨i,im,is'⟩ := onto s sx
      exact ⟨i,s,im,is',e⟩
    · rintro ⟨i,s,im,is',e⟩
      exact ⟨s,mf.2 _ _ im is',e⟩
  obtain ⟨U,au⟩ := zf.atoms c n g m
  obtain ⟨E,be,law⟩ := hf.1.1
  obtain ⟨p,app⟩ := law.2.1.total (be.2.1 U (au.openSet hn))
  obtain rfl := hf.sameMass zf hw cb tb hn fs hm (mf.widen xw) (mg.widen yw) if' ig ah au ca app
  refine law.mono zf hw ?_ app cd
  intro r ru
  obtain ⟨rc,i,s,im,is',e⟩ := (au r).1 ru
  exact (hy r).2 ⟨rc,s,mg.2 i s im is',e⟩

end IU844
