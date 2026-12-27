import IU4102ObserverGame
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w z J T s h h' h'' d i j k n m q x y v r p l u b D A : V}

def TraceStart (J s z b x : V) : Prop :=
  b = z → ∀ m p, val s z m → appendAt z z m p → TraceAgrees J p x

theorem emptyHistory (zz : void z) (w : V) : maps z z w :=
  ⟨fun a az => (zz a az).elim,fun a az => (zz a az).elim⟩

theorem followTrace (H : ZF V) (hw : omega w) (zz : void z)
    (trn : turns w T) (gs : strategy w s) (gen : ReplyDomain w J s x)
    (start : TraceStart J s z b x) :
    ∃ r, maps r w w ∧ obey w T s r (b = z) ∧ TraceAgrees J r x := by
  have ow := omegaOrd H hw
  obtain ⟨r,gr,follow,next⟩ := responseRun H hw gs gen T b z
  have turn {i j : V} (iw : i ∈ w) (ij : succ i j) (free : ¬ (j ∈ T ↔ b = z)) :
      i ∈ T ↔ b = z := by
    have rev := (trn.2 i iw).2 j ij
    exact ⟨fun it => Classical.byContradiction fun ne => free
        ⟨fun jt => ((rev.mp jt) it).elim,fun e => (ne e).elim⟩,
      fun e => Classical.byContradiction fun nt => free ⟨fun _ => e,fun _ => rev.mpr nt⟩⟩
  have prefixOK : ∀ i, i ∈ w → ¬ (i ∈ T ↔ b = z) → ∀ h, past r i h → TraceAgrees J h x := by
    obtain ⟨Bad,e⟩ := sep H w (fun i => ¬ (i ∈ T ↔ b = z) ∧
        ∃ h, past r i h ∧ ¬ TraceAgrees J h x)
      (both (.imp (iffF (.mem 0 1) (.eq 2 3)) .bot)
        (ex (both (pastF 5 1 0) (.imp (traceAgreesF 6 0 7) .bot))))
      (push T (push b (push z (push r (push J fun _ => x)))))
      (by intros; simp only [sat,iffS,andS,exS,pastS,traceAgreesS,push,Not])
    have clean : void Bad := by
      apply Classical.byContradiction
      intro hn
      obtain ⟨i,ib,min'⟩ := H.2.1 Bad hn
      obtain ⟨iw,free,h,ph,no⟩ := (e i).mp ib
      apply no
      rcases natCases H hw i iw with zi|⟨j,jw,ji⟩
      · rintro n y ⟨k,⟨m,km,_⟩,_⟩
        exact (zi k ((valPast ph).mp km).1).elim
      have own := turn jw ji free
      obtain ⟨p,pp⟩ := pastExists H r j
      have gp := pastMaps gr (ow.1 j jw) pp
      obtain ⟨u,pu⟩ := total gs (show history w p from ⟨j,jw,gp⟩)
      have ju := follow j jw own p gp (pastSub pp) u pu
      have ap := extendPastMove H gr pp jw hw ju ji ph
      rcases natCases H hw j jw with zj|⟨k,kw,kj⟩
      · have e₁ := emptyEq H zj zz
        have e₂ := emptyEq H (show void p from fun a ha => by
          obtain ⟨k,_,kj,_⟩ := gp.1 a ha
          exact zj k kj) zz
        have bz := own.mp ((trn.2 j jw).1 zj)
        subst j; subst p
        exact start bz u h pu ap
      have openK : ¬ (k ∈ T ↔ b = z) := by
        intro kt
        have rev := (trn.2 k kw).2 j kj
        have nk : k ∉ T := fun kT => rev.mp (own.mpr (kt.mp kT)) kT
        exact nk (kt.mpr (own.mp (rev.mpr nk)))
      obtain ⟨a,pa⟩ := pastExists H r k
      have ok : TraceAgrees J a x := Classical.byContradiction fun bad =>
        min' k ((ji k).mpr (.inl (succMem kj)))
          ((e k).mpr ⟨kw,openK,a,pa,bad⟩)
      obtain ⟨m,km⟩ := total gr kw
      have aa := extendPastMove H gr pa kw hw km kj pp
      obtain ⟨_,p',j',u',h',aa',kj',pu',ap',good⟩ := next k a m kw pa km ⟨openK,ok⟩
      have ep := appendEq H aa' aa
      have ej := succEq H kj' kj
      subst p'; subst j'
      have eu := unique gs pu' pu
      subst u'
      exact (appendEq H ap' ap) ▸ good
    exact fun i iw free h ph => Classical.byContradiction fun no =>
      clean i ((e i).mpr ⟨iw,free,h,ph,no⟩)
  refine ⟨r,gr,follow,?_⟩
  rintro n y ⟨i,ie,mi⟩
  have iw : i ∈ w := by
    obtain ⟨m,im,_⟩ := ie
    exact (typed gr im).1
  obtain ⟨j,jw,ij⟩ := hw.1.2 i iw
  have later : ∃ k, k ∈ w ∧ i ∈ k ∧ ¬ (k ∈ T ↔ b = z) := by
    by_cases own : j ∈ T ↔ b = z
    · obtain ⟨k,kw,jk⟩ := hw.1.2 j jw
      refine ⟨k,kw,(jk i).mpr (.inl (succMem ij)),?_⟩
      intro kt
      have rev := (trn.2 j jw).2 k jk
      have nt : j ∉ T := fun jt => (rev.mp (kt.mpr (own.mp jt))) jt
      exact nt (own.mpr (kt.mp (rev.mpr nt)))
    · exact ⟨j,jw,succMem ij,own⟩
  obtain ⟨k,kw,ik,free⟩ := later
  obtain ⟨p,pp⟩ := pastExists H r k
  exact prefixOK k kw free p pp n y
    ⟨i,(movePrefix pp).mpr ⟨ik,ie⟩,fun j ji ⟨u,ju⟩ => mi j ji ⟨u,((movePrefix pp).mp ju).2⟩⟩


end IU4102.Native
