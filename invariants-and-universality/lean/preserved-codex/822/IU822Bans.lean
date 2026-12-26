import IU822Direct
import IU822OpenLookup
import IU822RealChoice

/-! Ban indexing for §8.2.2. At an odd move the budget is charged to the
code of the even moves alone. For a fixed second-player strategy they
determine the full history, and therefore the unique ban at that code. -/
namespace IU822Internal
open FirstOrder FirstOrder.Language DiagProb Code StrategyCoding Oracle JoinProof
universe u
variable {M : Type u} [L.Structure M]

def bitPair (a : M) : Prop := ∃ b c, bit b ∧ bit c ∧ pairCode b c a

def restricted (p i : M) : Prop :=
  history p i ∧ ∀ j e a, add j j e → mem e i → app p e a → bitPair a

def evenPart (p i u : M) : Prop :=
  history p i ∧ ∃ j e l, add j j e ∧ succ e i ∧ succ j l ∧ history u l ∧
    ∀ n d, mem n l → add n n d → ∀ a, app u n a ↔ app p d a

def obeysII (s p i : M) : Prop :=
  ∀ j e d, add j j e → succ e d → mem d i →
    ∃ q a, prefixOf p q d ∧ app s q a ∧ app p d a

def charged (μ β u q B : M) : Prop :=
  ∃ k v a, enc u k ∧ banCode q B ∧ app μ B v ∧ app β k a ∧ sub v a

def banAt (s μ β k B : M) : Prop :=
  ∃ p i u q, restricted p i ∧ evenPart p i u ∧ obeysII s p i ∧
    app s p q ∧ enc u k ∧ charged μ β u q B

def banRow (s μ β k B : M) : Prop :=
  banAt s μ β k B ∨ (zero B ∧ ¬∃ C, banAt s μ β k C)

def banEntry (s μ β k t : M) : Prop :=
  ∃ B, orderedPair t k B ∧ banRow s μ β k B

namespace Code

theorem dbitPair {α : Type} (a : α) :
    Expressible (M := M) (fun valuation => bitPair (valuation a)) :=
  dex (dex (dand (dbit (.inl (.inr ()))) (dand (dbit (.inr ())) (dpairCode (.inl (.inr ())) (.inr ()) (.inl (.inl a))))))

theorem drestricted {α : Type} (p i : α) :
    Expressible (M := M) (fun valuation => restricted (valuation p) (valuation i)) :=
  dand (dhistory p i) (dall (dall (dall (dimp (dadd (.inl (.inl (.inr ()))) (.inl (.inl (.inr ()))) (.inl (.inr ()))) (dimp (dmem (.inl (.inr ())) (.inl (.inl (.inl i)))) (dimp (dapp (.inl (.inl (.inl p))) (.inl (.inr ())) (.inr ())) (dbitPair (.inr ()))))))))

theorem devenPart {α : Type} (p i u : α) :
    Expressible (M := M) (fun valuation => evenPart (valuation p) (valuation i) (valuation u)) :=
  dand (dhistory p i) (dex (dex (dex (dand (dadd (.inl (.inl (.inr ()))) (.inl (.inl (.inr ()))) (.inl (.inr ()))) (dand (dsucc (.inl (.inr ())) (.inl (.inl (.inl i)))) (dand (dsucc (.inl (.inl (.inr ()))) (.inr ())) (dand (dhistory (.inl (.inl (.inl u))) (.inr ())) (dall (dall (dimp (dmem (.inl (.inr ())) (.inl (.inl (.inr ())))) (dimp (dadd (.inl (.inr ())) (.inl (.inr ())) (.inr ())) (dall (diff (dapp (.inl (.inl (.inl (.inl (.inl (.inl u)))))) (.inl (.inl (.inr ()))) (.inr ())) (dapp (.inl (.inl (.inl (.inl (.inl (.inl p)))))) (.inl (.inr ())) (.inr ())))))))))))))))

theorem dobeysII {α : Type} (s p i : α) :
    Expressible (M := M) (fun valuation => obeysII (valuation s) (valuation p) (valuation i)) :=
  dall (dall (dall (dimp (dadd (.inl (.inl (.inr ()))) (.inl (.inl (.inr ()))) (.inl (.inr ()))) (dimp (dsucc (.inl (.inr ())) (.inr ())) (dimp (dmem (.inr ()) (.inl (.inl (.inl i)))) (dex (dex (dand (dprefixOf (.inl (.inl (.inl (.inl (.inl p))))) (.inl (.inr ())) (.inl (.inl (.inr ())))) (dand (dapp (.inl (.inl (.inl (.inl (.inl s))))) (.inl (.inr ())) (.inr ())) (dapp (.inl (.inl (.inl (.inl (.inl p))))) (.inl (.inl (.inr ()))) (.inr ())))))))))))

theorem dcharged {α : Type} (μ β u q B : α) :
    Expressible (M := M) (fun valuation => charged (valuation μ) (valuation β) (valuation u) (valuation q) (valuation B)) :=
  dex (dex (dex (dand (denc (.inl (.inl (.inl u))) (.inl (.inl (.inr ())))) (dand (dbanCode (.inl (.inl (.inl q))) (.inl (.inl (.inl B)))) (dand (dapp (.inl (.inl (.inl μ))) (.inl (.inl (.inl B))) (.inl (.inr ()))) (dand (dapp (.inl (.inl (.inl β))) (.inl (.inl (.inr ()))) (.inr ())) (dsub (.inl (.inr ())) (.inr ()))))))))

theorem dbanAt {α : Type} (s μ β k B : α) :
    Expressible (M := M) (fun valuation => banAt (valuation s) (valuation μ) (valuation β) (valuation k) (valuation B)) :=
  dex (dex (dex (dex (dand (drestricted (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (dand (devenPart (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ()))) (.inl (.inr ()))) (dand (dobeysII (.inl (.inl (.inl (.inl s)))) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (dand (dapp (.inl (.inl (.inl (.inl s)))) (.inl (.inl (.inl (.inr ())))) (.inr ())) (dand (denc (.inl (.inr ())) (.inl (.inl (.inl (.inl k))))) (dcharged (.inl (.inl (.inl (.inl μ)))) (.inl (.inl (.inl (.inl β)))) (.inl (.inr ())) (.inr ()) (.inl (.inl (.inl (.inl B)))))))))))))

theorem dbanRow {α : Type} (s μ β k B : α) :
    Expressible (M := M) (fun valuation => banRow (valuation s) (valuation μ) (valuation β) (valuation k) (valuation B)) :=
  dor (dbanAt s μ β k B) (dand (dzero B) (dnot (dex (dbanAt (.inl s) (.inl μ) (.inl β) (.inl k) (.inr ())))))

theorem dbanEntry {α : Type} (s μ β k t : α) :
    Expressible (M := M) (fun valuation => banEntry (valuation s) (valuation μ) (valuation β) (valuation k) (valuation t)) :=
  dex (dand (dorderedPair (.inl t) (.inl k) (.inr ())) (dbanRow (.inl s) (.inl μ) (.inl β) (.inl k) (.inr ())))

end Code

namespace Bans

def lowerDoubles (j e : M) : Prop :=
  ∀ n d, mem n j → add n n d → mem d e

def lowerBounded (j : M) : Prop := ∀ e, add j j e → lowerDoubles j e

theorem dlowerDoubles {α : Type} (j e : α) :
    Expressible (M := M) (fun valuation => lowerDoubles (valuation j) (valuation e)) :=
  dall (dall (dimp (dmem (.inl (.inr ())) (.inl (.inl j))) (dimp (dadd (.inl (.inr ())) (.inl (.inr ())) (.inr ())) (dmem (.inr ()) (.inl (.inl e))))))

theorem dlowerBounded {α : Type} (j : α) :
    Expressible (M := M) (fun valuation => lowerBounded (valuation j)) :=
  dall (dimp (dadd (.inl j) (.inl j) (.inr ())) (dlowerDoubles (.inl j) (.inr ())))

theorem double_lt (h : M ⊨ zf) {j e : M} (he : add j j e) : lowerDoubles j e := by
  have hd : (Set.univ : Set M).Definable₁ L {i | lowerBounded i} :=
    parameters (M := M) (n := 0) (k := 1)
      (dlowerBounded (α := Fin 0 ⊕ Fin 1) (.inr 0)) Fin.elim0
  suffices all : lowerBounded j from all e he
  refine zf_induction h hd ?_ ?_ j he.nat.1
  · exact fun z hz _ _ n _ hn => (hz n hn).elim
  intro i l hi ih hil t ht n d hn hadd
  obtain ⟨c,hc⟩ := zf_add h hi hi
  obtain ⟨u,hu⟩ := zf_succ h c
  obtain ⟨v,hv⟩ := zf_succ h u
  have eq := zf_add_unique h ht (dbl_step h hc hil hu hv)
  subst t
  apply (hv _).mpr
  apply Or.inl
  apply (hu _).mpr
  rcases (hil n).mp hn with hni | rfl
  · exact .inl (ih c hc n d hni hadd)
  · exact .inr (zf_add_unique h hadd hc)

theorem double_domain (h : M ⊨ zf) {j e l i n d : M} (he : add j j e)
    (hi : succ e i) (hl : succ j l) (hd : add n n d) : mem n l ↔ mem d i := by
  rw [hl n,hi d]
  constructor
  · rintro (hn | rfl)
    · exact .inl (double_lt h he n d hn hd)
    · exact .inr (zf_add_unique h hd he)
  · intro hdi
    rcases OpenRead.compare_nat h he.nat.1 hd.nat.1 with hn | hn | hn
    · exact .inl hn
    · exact .inr hn
    have hed := double_lt h hd j e hn he
    exact hdi.elim (fun hde => (zf_no_cycle h hde hed).elim)
      (fun eq => (zf_no_mem_self h e (eq ▸ hed)).elim)

def readEven (p n a : M) : Prop :=
  ∃ d, (add n n d) ∧ (app p d a)

theorem dreadEven {α : Type} (p n a : α) :
    Expressible (M := M) (fun valuation => readEven (valuation p) (valuation n) (valuation a)) :=
  dex (dand (dadd (.inl n) (.inl n) (.inr ())) (dapp (.inl p) (.inr ()) (.inl a)))

def readEvenPair (p n b : M) : Prop :=
  ∃ a, (orderedPair b n a) ∧ (readEven p n a)

theorem dreadEvenPair {α : Type} (p n b : α) :
    Expressible (M := M) (fun valuation => readEvenPair (valuation p) (valuation n) (valuation b)) :=
  dex (dand (dorderedPair (.inl b) (.inl n) (.inr ())) (dreadEven (.inl p) (.inl n) (.inr ())))

theorem readEven_iff (h : M ⊨ zf) {n d : M} (hd : add n n d) (p a : M) :
    readEven p n a ↔ app p d a := by
  refine ⟨?_,fun ha => ⟨d,hd,ha⟩⟩
  rintro ⟨e,he,ha⟩
  exact zf_add_unique h he hd ▸ ha

end Bans
open Bans

theorem evenPart.read (h : M ⊨ zf) {p i u n d : M} (hu : evenPart p i u)
    (hd : add n n d) (a : M) : app u n a ↔ app p d a := by
  obtain ⟨⟨_,_,_,gp⟩,j,e,l,he,hi,hl,⟨_,_,_,gu⟩,read⟩ := hu
  have iff := double_domain h he hi hl hd
  exact ⟨fun ha => (read n d (app_typed gu ha).1 hd a).mp ha,
    fun ha => (read n d (iff.mpr (app_typed gp ha).1) hd a).mpr ha⟩

theorem evenPart.length (h : M ⊨ zf) {p i u j e l : M} (hu : evenPart p i u)
    (he : add j j e) (hi : succ e i) (hl : succ j l) : history u l := by
  obtain ⟨_,m,d,s,hd,hi',hs,hu',_⟩ := hu
  have ed := succ_injective h hi' hi
  subst d
  have em := (position_unique h he.nat.2.2).unique
    (show position e m from ⟨e,hd,Or.inl rfl⟩) ⟨e,he,Or.inl rfl⟩
  subst m
  exact zf_succ_unique h hs hl ▸ hu'

theorem evenPart.unique (h : M ⊨ zf) {p i u v : M} (hu : evenPart p i u)
    (hv : evenPart p i v) : u = v := by
  obtain ⟨j,e,l,he,hi,hl,⟨_,_,_,gu⟩,_⟩ := hu.2
  obtain ⟨_,_,_,gv⟩ := hv.length h he hi hl
  refine graph.ext h gu gv ?_
  intro n a
  have same (hn : mem n l) : app u n a ↔ app v n a := by
    have hn' := (he.nat.1.succ h hl).mem_nat h n hn
    obtain ⟨d,hd⟩ := zf_add h hn' hn'
    exact (hu.read h hd a).trans (hv.read h hd a).symm
  exact ⟨fun ha => (same (app_typed gu ha).1).mp ha,
    fun ha => (same (app_typed gv ha).1).mpr ha⟩

theorem zf_evenPart (h : M ⊨ zf) {p i j e : M} (hp : history p i)
    (he : add j j e) (hi : succ e i) : ∃! u, evenPart p i u := by
  obtain ⟨l,hl⟩ := zf_succ h j
  have hnl := he.nat.1.succ h hl
  obtain ⟨w,hw,hwi,gp⟩ := hp
  have hd : (Set.univ : Set M).Definable₂ L {q | readEvenPair p q.1 q.2} :=
    parameters (M := M) (n := 1) (k := 2)
      (dreadEvenPair (α := Fin 1 ⊕ Fin 2) (.inl 0) (.inr 0) (.inr 1)) ![p]
  have ht : ∀ n, mem n l → ∃! a, readEven p n a := by
    intro n hn
    have hnn := hnl.mem_nat h n hn
    obtain ⟨d,hd'⟩ := zf_add h hnn hnn
    exact (existsUnique_congr (readEven_iff h hd' p)).mpr
      (gp.2 d ((double_domain h he hi hl hd').mp hn))
  obtain ⟨u,gu,eu⟩ := CodeChoice.replaceGraph h l w (readEven p) hd ht (by
    rintro _ _ _ ⟨_,_,ha⟩
    exact (app_typed gp ha).2)
  have hu : evenPart p i u :=
    ⟨⟨w,hw,hwi,gp⟩,j,e,l,he,hi,hl,⟨w,hw,(hw.mem_iff _).mpr hnl,gu⟩,
      fun n _ hn hd' a => (eu n a hn).trans (readEven_iff h hd' p a)⟩
  exact ⟨u,hu,fun _ hv => evenPart.unique h hv hu⟩

theorem restricted.bit (h : M ⊨ zf) {p i u : M} (hp : restricted p i)
    (hu : evenPart p i u) : ∀ n a, app u n a → bitPair a := by
  intro n a ha
  obtain ⟨_,_,l,_,_,_,⟨w,hw,hl,gu⟩,_⟩ := hu.2
  have hn := (show nat l from ⟨w,hw,hl⟩).mem_nat h _ (app_typed gu ha).1
  obtain ⟨d,hd⟩ := zf_add h hn hn
  have hpd := (hu.read h hd a).mp ha
  obtain ⟨_,_,_,gp⟩ := hp.1
  exact hp.2 n d a hd (app_typed gp hpd).1 hpd

theorem followsII.obeysII (h : M ⊨ zf) {s z p i : M} (hf : followsII z s)
    (hp : prefixOf z p i) : IU822Internal.obeysII s p i := by
  intro j e d he hed hdi
  obtain ⟨f,k,q,a,hf,hfk,hq,hsa,hza⟩ := hf j he.nat.1
  have ef := zf_add_unique h hf he
  subst f
  have ek := zf_succ_unique h hfk hed
  subst k
  obtain ⟨w,hw,hwi,_⟩ := hp.1
  have hi : nat i := ⟨w,hw,hwi⟩
  exact ⟨q,a,⟨hq.1,fun n hn b =>
    (hq.2 n hn b).trans (hp.2 n (hi.transitive h _ _ hdi hn) b).symm⟩,
    hsa,(hp.2 d hdi a).mpr hza⟩

theorem writesPair.restricted (h : M ⊨ zf) {z r w p i : M} (hw : writesPair z r w)
    (hz : baire z) (hp : prefixOf z p i) : IU822Internal.restricted p i := by
  refine ⟨hp.1,?_⟩
  intro j e a he hei ha
  obtain ⟨f,q,b,c,hf,hq,hbc,hb,hc⟩ := hw.2.2 j he.nat.1
  have ef := zf_add_unique h hf he
  subst f
  obtain ⟨_,_,gz⟩ := hz
  have eq := app_unique gz hq ((hp.2 e hei a).mp ha)
  subst q
  obtain ⟨_,_,_,tr,gr⟩ := hw.1
  obtain ⟨_,_,_,tw,gw⟩ := hw.2.1
  exact ⟨b,c,(tr _).mp (app_typed gr hb).2,(tw _).mp (app_typed gw hc).2,hbc⟩

theorem evenPart.same_length (h : M ⊨ zf) {p i q j u : M} (hp : evenPart p i u)
    (hq : evenPart q j u) : i = j := by
  obtain ⟨_,m,d,l,hd,hi,hl,hu,_⟩ := hp
  obtain ⟨_,n,e,t,he,hj,ht,hv,_⟩ := hq
  have et := history_length h hv hu
  subst t
  have en := succ_injective h ht hl
  subst n
  have ee := zf_add_unique h he hd
  subst e
  exact zf_succ_unique h hi hj

/-- On a prescribed even word the intervening strategy moves are forced by
the odd prefixes. The induction is over the model's own finite ordinals. -/
theorem obeysII.unique (h : M ⊨ zf) {s p i q j u : M} (hs : strategy s)
    (hp : obeysII s p i) (hq : obeysII s q j) (ep : evenPart p i u)
    (eq : evenPart q j u) : p = q := by
  have ej := evenPart.same_length h eq ep
  subst j
  obtain ⟨w,hw,hwi,gp⟩ := ep.1
  obtain ⟨_,_,_,gq⟩ := eq.1
  have hi : nat i := ⟨w,hw,hwi⟩
  have hd : (Set.univ : Set M).Definable₁ L {j | sub j i → agrees p q j} :=
    parameters (M := M) (n := 3) (k := 1)
      (dimp (dsub (α := Fin 3 ⊕ Fin 1) (.inr 0) (.inl 0))
        (dagrees (α := Fin 3 ⊕ Fin 1) (.inl 1) (.inl 2) (.inr 0))) ![i,p,q]
  have step : sub i i → agrees p q i := by
    refine zf_induction h hd ?_ ?_ i hi
    · exact fun z hz _ n hn => (hz n hn).elim
    intro k l hk ih hkl hli n hn
    have hki : mem k i := hli k hkl.self
    have ha : agrees p q k := ih (fun t ht => hi.transitive h k t hki ht)
    rcases (hkl n).mp hn with hnk | rfl
    · exact ha n hnk
    obtain ⟨m,⟨e,he,he' | he'⟩,_⟩ := position_unique h hk
    · subst e
      exact fun a => (ep.read h he a).symm.trans (eq.read h he a)
    obtain ⟨v,a,hv,hsa,hpa⟩ := hp m e _ he he' hki
    obtain ⟨t,b,ht,hsb,hqb⟩ := hq m e _ he he' hki
    have et := CodeChoice.prefix_eq h ha hv ht
    subst t
    have eb := (hs.eval hv.1).unique hsb hsa
    subst b
    exact fun c => ⟨fun hpc => app_unique gp hpa hpc ▸ hqb,
      fun hqc => app_unique gq hqb hqc ▸ hpa⟩
  have same := step (fun _ hi' => hi')
  exact graph.ext h gp gq fun k a =>
    ⟨fun ha => (same _ (app_typed gp ha).1 a).mp ha,
     fun ha => (same _ (app_typed gq ha).1 a).mpr ha⟩

theorem banCode.unique (h : M ⊨ zf) {q B C : M} (hb : banCode q B)
    (hc : banCode q C) : B = C :=
  zf_extensionality h B C (fun x => (hb.2.2 x).trans (hc.2.2 x).symm)

theorem banAt.unique (h : M ⊨ zf) {s μ β k B C : M} (hs : strategy s)
    (hb : banAt s μ β k B) (hc : banAt s μ β k C) : B = C := by
  obtain ⟨p,i,u,a,hp,ep,op,hsa,hu,_,_,_,_,hb,_⟩ := hb
  obtain ⟨q,j,v,b,_,eq,oq,hsb,hv,_,_,_,_,hc,_⟩ := hc
  have ev := hv.inj h hu
  subst v
  have e := obeysII.unique h hs op oq ep eq
  subst q
  have eb := (hs.eval hp.1).unique hsb hsa
  subst b
  exact hb.unique h hc

theorem banAt.typed {s μ β k B : M} (hb : banAt s μ β k B) : nat k := by
  obtain ⟨_,_,_,_,_,_,_,_,he,_⟩ := hb
  exact he.nat

theorem banAt.budget (h : M ⊨ zf) {s μ β k B : M} (hb : banAt s μ β k B) :
    ∃ v a, app μ B v ∧ app β k a ∧ sub v a := by
  obtain ⟨_,_,_,_,_,_,_,_,hk,l,v,a,hl,_,hv,ha,hsub⟩ := hb
  obtain ⟨_,hu⟩ := hk.history
  have el := (enc_total h hu).unique hl hk
  subst l
  exact ⟨v,a,hv,ha,hsub⟩

theorem banRow.total (h : M ⊨ zf) {s : M} (hs : strategy s) (μ β k : M) :
    ∃! B, banRow s μ β k B := by
  by_cases he : ∃ B, banAt s μ β k B
  · obtain ⟨B,hb⟩ := he
    refine ⟨B,Or.inl hb,?_⟩
    rintro C (hc | ⟨_,hno⟩)
    · exact banAt.unique h hs hc hb
    · exact (hno ⟨B,hb⟩).elim
  obtain ⟨o,ho⟩ := zf_empty h
  refine ⟨o,Or.inr ⟨ho,he⟩,?_⟩
  rintro C (hc | ⟨hc,_⟩)
  · exact (he ⟨C,hc⟩).elim
  · exact zf_zero_unique h hc ho

theorem banRow.borel (h : M ⊨ zf) {s μ β k B : M} (hm : borelProbability μ)
    (hb : banRow s μ β k B) : DiagProb.borel B := by
  rcases hb with hb | ⟨hz,_⟩
  · obtain ⟨_,_,hμ,_⟩ := hb.budget h
    obtain ⟨_,_,hD,gμ,_⟩ := hm
    exact (hD.2 B).mp (app_typed gμ hμ).1
  · exact zf_borel_empty h hz

theorem banRow.budget (h : M ⊨ zf) {s μ β k B Y a : M} (hm : borelProbability μ)
    (hβ : sequenceIn β Y) (hb : banRow s μ β k B) (ha : app β k a) :
    ∃ v, app μ B v ∧ sub v a := by
  rcases hb with hb | ⟨hz,_⟩
  · obtain ⟨v,u,hμ,hu,hs⟩ := hb.budget h
    obtain ⟨_,_,gβ⟩ := hβ
    have eu := app_unique gβ hu ha
    subst u
    exact ⟨v,hμ,hs⟩
  · obtain ⟨_,_,_,_,_,⟨_,_,o,_,_,_,ho,_,_,hμ⟩,_⟩ := hm
    have eo := zf_zero_unique h ho hz
    subst o
    exact ⟨B,hμ,fun x hx => (hz x hx).elim⟩

/-- Each index has at most one charge. A missing charge means the empty set.
In particular every charged ban at index k is the entire kth entry. -/
theorem zf_bans (h : M ⊨ zf) {s μ : M} (hs : strategy s) (hm : borelProbability μ)
    (β : M) : ∃ X D, borelFamily D ∧ sequenceIn X D ∧
      (∀ k B, nat k → (app X k B ↔ banRow s μ β k B)) ∧
      (∀ k B, banAt s μ β k B → app X k B) := by
  obtain ⟨w,hw⟩ := zf_omega h
  obtain ⟨D,hD,_⟩ := zf_borelFamily h
  have hd : (Set.univ : Set M).Definable₂ L {q | banEntry s μ β q.1 q.2} :=
    parameters (M := M) (n := 3) (k := 2)
      (dbanEntry (α := Fin 3 ⊕ Fin 2) (.inl 0) (.inl 1) (.inl 2) (.inr 0) (.inr 1))
      ![s,μ,β]
  obtain ⟨X,gX,eX⟩ := CodeChoice.replaceGraph h w D (banRow s μ β) hd
    (fun k _ => banRow.total h hs μ β k)
    (fun _ B _ hb => (hD.2 B).mpr (hb.borel h hm))
  exact ⟨X,D,hD,⟨w,hw,gX⟩,fun k B hk => eX k B ((hw.mem_iff k).mpr hk),
    fun k B hb => (eX k B ((hw.mem_iff k).mpr hb.typed)).mpr (.inl hb)⟩

theorem charged.against (h : M ⊨ zf) {μ β u q B z i p s r w k : M}
    (hc : charged μ β u q B) (hz : baire z) (hw : writesPair z r w)
    (hf : followsII z s) (hp : prefixOf z p i) (hsq : app s p q)
    (hu : evenPart p i u) (hk : enc u k) : banAt s μ β k B :=
  ⟨p,i,u,q,hw.restricted h hz hp,hu,hf.obeysII h hp,hsq,hk,hc⟩

/-- The empty internal list encodes the empty ban at code zero. -/
theorem zf_ban_empty (h : M ⊨ zf) {o : M} (ho : zero o) : banCode o o := by
  obtain ⟨w,hw⟩ := zf_omega h
  have go' : graph o o w :=
    ⟨fun t ht => (ho t ht).elim,fun t ht => (ho t ht).elim⟩
  have hh : history o o := ⟨w,hw,hw.1.mem_zero h ho,go'⟩
  obtain ⟨k,hk,_⟩ := enc_total h hh
  have eco : prefixCode o o k := ⟨o,⟨hh,fun _ _ _ => Iff.rfl⟩,hk⟩
  have ek := eco.zero_eq h ho
  subst k
  have subo : cantorSubset o := fun x hx => (ho x hx).elim
  refine ⟨⟨subo,fun x hx => (ho x hx).elim⟩,
    ⟨subo,fun _ _ _ => ⟨o,ho.nat h,fun y _ _ => ho y⟩⟩,?_⟩
  intro x
  refine ⟨fun hx => (ho x hx).elim,?_⟩
  rintro ⟨_,t,l,i,_,_,_,ht,hl,hi,_⟩
  have et := ht.inj h hk
  subst t
  have el := history_length h hl hh
  subst l
  exact (ho i hi).elim

/-- A singleton list containing the code of the center's prefix is an
internal ban code for the prescribed cylinder. -/
theorem zf_ban_cylinder (h : M ⊨ zf) {B r n : M} (hr : binary r) (hn : nat n)
    (hc : cylinder B r n) : ∃ q, nat q ∧ banCode q B := by
  obtain ⟨p,hp,_⟩ := zf_playPrefix h (hr.baire h) hn
  obtain ⟨k,hk,_⟩ := enc_total h hp.1
  obtain ⟨w,hw⟩ := zf_omega h
  obtain ⟨o,ho⟩ := zf_empty h
  obtain ⟨l,hl⟩ := zf_succ h o
  have go' : graph o o w :=
    ⟨fun t ht => (ho t ht).elim,fun t ht => (ho t ht).elim⟩
  obtain ⟨t,gt,ht,_⟩ := go'.extend h hl ((hw.mem_iff k).mpr hk.nat)
  have htl : history t l := ⟨w,hw,(hw.mem_iff _).mpr ((zero.nat h ho).succ h hl),gt⟩
  obtain ⟨q,hq,_⟩ := enc_total h htl
  obtain ⟨hop,hcl⟩ := cylinder_clopen hc hn
  refine ⟨q,hq.nat,hop,hcl,?_⟩
  intro x
  rw [hc x]
  apply and_congr_right
  intro _
  constructor
  · intro ha
    exact ⟨t,l,o,k,p,n,hq,htl,hl.self,ht,hk,hp.1,
      fun i hi a => (hp.2 i hi a).trans (ha i hi a).symm⟩
  · rintro ⟨u,m,i,c,v,d,hu,hm,hi,huc,hvc,hx⟩
    have eu := hu.inj h hq
    subst u
    have em := history_length h hm htl
    subst m
    have ei := ((hl i).mp hi).elim (fun hio => (ho i hio).elim) id
    subst i
    have ec := app_unique gt huc ht
    subst c
    have ev := hvc.inj h hk
    subst v
    have ed := history_length h hx.1 hp.1
    subst d
    exact fun j hj b => (hx.2 j hj b).symm.trans (hp.2 j hj b)

end IU822Internal
