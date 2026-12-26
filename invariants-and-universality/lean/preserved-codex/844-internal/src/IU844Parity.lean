import IU844Choice

/-! Finite cancellation and the intervening turns in the actual AD game. -/
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w n m a b i j x y z f g D : M}
set_option maxHeartbeats 11000000

def Injection (a b : M) : Prop := ∃ f, Maps f a b ∧ InjectiveGraph f

theorem Injection.reduce (zf : ZF M) (s : Succ a b) (t : Succ b m)
    (h : Injection m b) : Injection b a := by
  obtain ⟨f,hf,inj⟩ := h
  obtain ⟨k,hk⟩ := hf.1.total t.mem
  have kb := hf.2 b k t.mem hk
  let R := fun i j => ∃ v, App f i v ∧ ((v = a ∧ j = k) ∨ (¬ v = a ∧ j = v))
  have dR : Internal₂ R := by
    intro α u v hu hv
    unfold R
    inside
  have tR : ∀ i, i ∈ᵐ b → ∃! j, R i j := by
    intro i hi
    obtain ⟨v,hv⟩ := hf.1.total (t.sub i hi)
    by_cases av : v = a
    · refine ⟨k,⟨v,hv,.inl ⟨av,rfl⟩⟩,?_⟩
      rintro j ⟨w,hw,⟨_,e⟩|⟨ne,_⟩⟩
      · exact e
      · exact absurd ((hf.1.unique hw hv).trans av) ne
    · refine ⟨v,⟨v,hv,.inr ⟨av,rfl⟩⟩,?_⟩
      rintro j ⟨w,hw,⟨e,_⟩|⟨_,eq⟩⟩
      · exact absurd ((hf.1.unique hv hw).trans e) av
      · exact eq.trans (hf.1.unique hw hv)
  obtain ⟨g,hg,r⟩ := zf.graphOf R b dR tR
  have no : ∀ i, i ∈ᵐ b → ¬ App f i k :=
    fun i hi h => zf.not_mem_self b (inj i b k h hk ▸ hi)
  refine ⟨g,⟨hg,?_⟩,?_⟩
  · intro i j hi a'
    obtain ⟨_,v,hv,rep⟩ := (r i j).1 a'
    rcases rep with ⟨rfl,rfl⟩|⟨ne,rfl⟩
    · rcases (s _).1 kb with ha|e
      · exact ha
      · exact absurd (e.symm ▸ hv) (no i hi)
    · exact ((s _).1 (hf.2 i _ (t.sub i hi) hv)).resolve_right ne
  · intro i j l hi hj
    obtain ⟨ib,u,hu,ru⟩ := (r i l).1 hi
    obtain ⟨jb,v,hv,rv⟩ := (r j l).1 hj
    rcases ru with ⟨eu,el⟩|⟨_,el⟩ <;> rcases rv with ⟨ev,er⟩|⟨_,er⟩
    · exact inj i j a (eu ▸ hu) (ev ▸ hv)
    · exact absurd (show App f j k from (er.symm.trans el) ▸ hv) (no j jb)
    · exact absurd (show App f i k from (el.symm.trans er) ▸ hu) (no i ib)
    · exact inj i j l (el.symm ▸ hu) (er.symm ▸ hv)

theorem ZF.pigeonhole (zf : ZF M) (hw : Omega w) (hn : n ∈ᵐ w)
    (s : Succ n m) : ¬ Injection m n := by
  let P := fun i : M => ∀ j, Succ i j → ¬ Injection j i
  have d : PredD (fun v : Fin 1 → M => P (v 0)) := by
    unfold P Injection InjectiveGraph
    repeat' first | apply FO.maps | apply FO.succ | in_step
  refine zf.inductionOn hw P d ?_ ?_ n hn m s
  · rintro a e j t ⟨f,mf,_⟩
    obtain ⟨k,hk⟩ := mf.1.total t.mem
    exact e k (mf.2 a k t.mem hk)
  · intro a b _ t p j u h
    exact p b t (h.reduce zf t u)

theorem ZF.noLarger (zf : ZF M) (hw : Omega w)
    (hi : i ∈ᵐ w) (hj : j ∈ᵐ w) (hij : i ∈ᵐ j) (h : Injection j i) : False := by
  obtain ⟨a,s,_⟩ := hw.1.2 i hi
  have sub := (zf.succBelow hw hj s hij).elim (zf.transitiveNat hw hj a)
    (fun e => e.symm ▸ Sub.refl j)
  obtain ⟨f,mf,inj⟩ := h
  obtain ⟨g,mg,p⟩ := zf.initial mf sub
  exact zf.pigeonhole hw hi s ⟨g,mg,fun x y z u v =>
    inj x y z ((p x (mg.1.domain u) z).1 u) ((p y (mg.1.domain v) z).1 v)⟩

def Transport (f g a b : M) : Prop := ∃ i, App f i a ∧ App g i b

theorem transportTotal {A B : M} (hf : Onto f i A) (inj : InjectiveGraph f)
    (hg : Onto g i B) (ha : a ∈ᵐ A) :
    ∃! b, Transport f g a b := by
  obtain ⟨j,hj,app⟩ := hf.2 a ha
  obtain ⟨k,hk⟩ := hg.1.1.total hj
  refine ⟨k,⟨j,app,hk⟩,?_⟩
  rintro l ⟨t,ht,hl⟩
  obtain rfl := inj j t a app ht
  exact hg.1.1.unique hl hk

theorem transportLeft {A : M} (hf : Maps f i A) (h : Transport f g a b) : a ∈ᵐ A := by
  obtain ⟨k,hk,_⟩ := h
  exact hf.2 k a (hf.1.domain hk) hk

theorem transportRight {B : M} (hg : Maps g i B) (h : Transport f g a b) : b ∈ᵐ B := by
  obtain ⟨k,_,hk⟩ := h
  exact hg.2 k b (hg.1.domain hk) hk

theorem transportInj {A : M} (hf : Graph f A) (inj : InjectiveGraph g)
    (ha : Transport f g a z) (hb : Transport f g b z) : a = b := by
  obtain ⟨i,hi,ig⟩ := ha
  obtain ⟨j,hj,jg⟩ := hb
  obtain rfl := inj i j z ig jg
  exact hf.unique hi hj

theorem NAdd.inject (h : NAdd i j a) (k : NAdd i j b) (zf : ZF M) : Injection a b := by
  obtain ⟨A,B,d,u,⟨f,mf,if'⟩,⟨g,mg,ig⟩⟩ := h
  obtain ⟨P,Q,e,v,⟨r,mr,ir⟩,⟨s,ms,is'⟩⟩ := k
  let R := fun x y => Transport f r x y ∨ Transport g s x y
  have dR : Internal₂ R := by
    intro α x y hx hy
    unfold R Transport
    inside
  have tt : ∀ x, x ∈ᵐ a → ∃! y, R x y := by
    intro x hx
    rcases (u x).1 hx with l|l
    · obtain ⟨y,hy,un⟩ := transportTotal mf if' mr l
      refine ⟨y,.inl hy,?_⟩
      rintro z (h|h)
      · exact un z h
      · exact absurd (transportLeft mg.1 h) (d x l)
    · obtain ⟨y,hy,un⟩ := transportTotal mg ig ms l
      refine ⟨y,.inr hy,?_⟩
      rintro z (h|h)
      · exact absurd l (d x (transportLeft mf.1 h))
      · exact un z h
  obtain ⟨t,mt,rep⟩ := zf.graphOf R a dR tt
  refine ⟨t,⟨mt,?_⟩,?_⟩
  · intro x y _ h
    exact (v y).2 (((rep x y).1 h).2.imp (transportRight mr.1) (transportRight ms.1))
  · intro x y z h1 h2
    rcases ((rep x z).1 h1).2 with p|p <;> rcases ((rep y z).1 h2).2 with q|q
    · exact transportInj mf.1.1 ir p q
    · exact absurd (transportRight ms.1 q) (e z (transportRight mr.1 p))
    · exact absurd (transportRight ms.1 p) (e z (transportRight mr.1 q))
    · exact transportInj mg.1.1 is' p q

theorem NAdd.unique (h : NAdd i j a) (k : NAdd i j b)
    (zf : ZF M) (hw : Omega w) (ha : a ∈ᵐ w) (hb : b ∈ᵐ w) : a = b := by
  rcases zf.trichotomy hw ha hb with t|t|t
  · exact False.elim (zf.noLarger hw ha hb t (k.inject h zf))
  · exact t
  · exact False.elim (zf.noLarger hw hb ha t (h.inject k zf))

theorem DoubleRun.odd (h : DoubleRun w D) (zf : ZF M) (hw : Omega w)
    (ai : App D i a) (s : Succ a b) : ¬ Even w b := by
  rintro ⟨j,hj,sum⟩
  have hi := h.1.1.domain ai
  have ha := h.1.2 i a hi ai
  have hb := zf.smem hw ha s
  obtain ⟨k,hk⟩ := h.1.1.total hj
  obtain rfl := (h.add zf hw hk).unique sum zf hw (h.1.2 j k hj hk) hb
  rcases zf.trichotomy hw hi hj with t|t|t
  · obtain ⟨l,sl,_⟩ := hw.1.2 i hi
    obtain ⟨v,u,sv,su,hl⟩ := h.2.2 i l a hi sl ai
    obtain rfl := zf.succUnique s sv
    rcases zf.succBelow hw hj sl t with lj|lj
    · exact zf.asymm su.mem (h.strict zf hw hl hk lj)
    · subst j
      obtain rfl := h.1.1.unique hk hl
      exact zf.not_mem_self _ su.mem
  · subst j
    obtain rfl := h.1.1.unique ai hk
    exact zf.not_mem_self _ s.mem
  · exact zf.asymm s.mem (h.strict zf hw hk ai t)

end IU844
