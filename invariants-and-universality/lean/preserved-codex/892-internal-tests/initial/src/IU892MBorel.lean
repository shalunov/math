import IU892MTower

/-! Internal Borel closure, including the last intersection in the print.
All complement sequences and unions are sets in the model. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

variable {c w x a b d s f h : M}

theorem ZF.diff (Z : ZF M) (x a : M) : ∃ b, DiffSet b x a :=
  Z.cut x (fun e => ¬ e arg ∈ₘ e (param a)) (by apply D.neg; apply D.atom)

theorem ZF.collect (Z : ZF M) {w : M} (hf : Graph f w) : ∃ a, SeqUnion a f w := by
  obtain ⟨r,hr⟩ := Z.repl w (fun i a => Get f i a)
    (D.Get (M := M) (par f) fstV sndV).two (by
      intro i hi
      obtain ⟨a,ha⟩ := hf.2.1 i hi
      exact ⟨a,ha,fun _ h => hf.2.2 _ _ _ h ha⟩)
  obtain ⟨a,ha⟩ := Z.union r
  refine ⟨a,fun t => (ha t).trans ?_⟩
  constructor
  · rintro ⟨b,hb,h⟩
    obtain ⟨i,hi,he⟩ := (hr b).mp hb
    exact ⟨i,b,hi,he,h⟩
  · rintro ⟨i,b,hi,he,h⟩
    exact ⟨b,(hr b).mpr ⟨i,hi,he⟩,h⟩

theorem ZF.borels (Z : ZF M) (c w : M) : ∃ s, Borels s c w := by
  obtain ⟨p,hp⟩ := Z.power c
  obtain ⟨s,hs⟩ := Z.cut p (fun e => BorelSet (e arg) (e (param c)) (e (param w)))
    (by apply D.BorelSet)
  exact ⟨s,fun a => (hs a).trans ⟨And.right,fun ha => ⟨(hp a).mpr ha.1,ha⟩⟩⟩

theorem BorelSet.diff (hd : DiffSet b c a) (ha : BorelSet a c w) : BorelSet b c w :=
  ⟨fun x h => ((hd x).mp h).1,fun s hs => hs.1.2.2.1 a b (ha.2 s hs) hd⟩

theorem BorelSet.join (hd : JoinSet d a b) (ha : BorelSet a c w) (hb : BorelSet b c w) :
    BorelSet d c w := by
  refine ⟨?_,fun s hs => hs.1.2.2.2.1 a b d (ha.2 s hs) (hb.2 s hs) hd⟩
  intro x h
  exact ((hd x).mp h).elim (ha.1 x) (hb.1 x)

theorem BorelSet.seq (hu : SeqUnion b f w) (hf : Graph f w)
    (h : ∀ i a, Get f i a → BorelSet a c w) : BorelSet b c w := by
  refine ⟨?_,fun s hs => hs.1.2.2.2.2 f b ⟨hf,fun i a he => (h i a he).2 s hs⟩ hu⟩
  intro t ht
  obtain ⟨i,a,_,he,hm⟩ := (hu t).mp ht
  exact (h i a he).1 t hm

theorem Borels.sigma (hs : Borels s c w) : BaseSigma s c w := by
  refine ⟨⟨fun a ha => ((hs a).mp ha).1,(hs c).mpr ⟨fun _ h => h,fun _ h => h.1.2.1⟩,
    fun a b ha hd => (hs b).mpr (((hs a).mp ha).diff hd),
    fun a b d ha hb hd => (hs d).mpr (BorelSet.join hd ((hs a).mp ha) ((hs b).mp hb)),
    fun f b hf hu => (hs b).mpr (BorelSet.seq hu hf.1
      (fun _ a e => (hs a).mp (hf.range e)))⟩,?_⟩
  intro a t ht he
  exact (hs a).mpr ⟨fun _ h => ((he _).mp h).1,fun _ h => h.2 a t ht he⟩

def MeetIn (a x f w : M) : Prop :=
  ∀ t, t ∈ₘ a ↔ t ∈ₘ x ∧ ∀ i b, i ∈ₘ w → Get f i b → t ∈ₘ b

theorem ZF.meet (Z : ZF M) (x f w : M) : ∃ a, MeetIn a x f w :=
  Z.cut x (fun e => ∀ i b, i ∈ₘ e (param w) → Get (e (param f)) i b → e arg ∈ₘ b)
    (by apply D.all; apply D.all; apply D.imp; apply D.atom; apply D.imp; apply D.Get; apply D.atom)

theorem SigmaIn.meet (Z : ZF M) (hs : SigmaIn s x w) (hf : MapTo f w s)
    (ha : MeetIn a x f w) : a ∈ₘ s := by
  let R : Env2 M → Prop := fun e => ∃ b, Get (e (par f)) (e fstV) b ∧
    DiffSet (e sndV) (e (par x)) b
  have dR : D R := by
    unfold R; apply D.ex; apply D.conj; apply D.Get; apply D.DiffSet
  obtain ⟨g,hg,he⟩ := Z.makeMap w s R dR (by
    intro i hi
    obtain ⟨b,hb⟩ := hf.total hi
    obtain ⟨m,hm⟩ := Z.diff x b
    refine ⟨m,⟨hs.2.2.1 b m (hf.range hb) hm,b,hb,hm⟩,?_⟩
    rintro t ⟨_,b',hb',ht⟩
    have e : b' = b := hf.single hb' hb
    subst b'
    exact Z.ext fun u => (ht u).trans (hm u).symm)
  obtain ⟨u,hu⟩ := Z.collect hg.1
  refine hs.2.2.1 u a (hs.2.2.2.2 g u hg hu) ?_
  intro t
  refine (ha t).trans ?_
  constructor
  · rintro ⟨ht,h⟩
    refine ⟨ht,fun htu => ?_⟩
    obtain ⟨i,b,_,hb,hm⟩ := (hu t).mp htu
    obtain ⟨v,hv,hd⟩ := he i b hb
    exact ((hd t).mp hm).2 (h i v (hf.1.domain hv) hv)
  · rintro ⟨ht,hn⟩
    refine ⟨ht,fun i b _ hb => ?_⟩
    by_contra hnb
    have hi := hf.1.domain hb
    obtain ⟨d,hd⟩ := hg.total hi
    obtain ⟨v,hv,he'⟩ := he i d hd
    have e : v = b := hf.single hv hb
    subst v
    exact hn ((hu t).mpr ⟨i,d,hi,hd,(he' t).mpr ⟨ht,hnb⟩⟩)

theorem meet_borel (Z : ZF M) (hf : Graph f w)
    (h : ∀ i b, Get f i b → BorelSet b c w) (ha : MeetIn a c f w) : BorelSet a c w :=
  ⟨fun _ e => ((ha _).mp e).1,fun s hs =>
    hs.1.meet Z ⟨hf,fun i b e => (h i b e).2 s hs⟩ ha⟩

theorem meet_relation (Z : ZF M) (hh : ProductOf h c c) (hf : Graph f w)
    (hB : ∀ i b, Get f i b → BorelRelation b c w) (ha : MeetIn a h f w) :
    BorelRelation a c w := by
  refine ⟨h,hh,fun _ e => ((ha _).mp e).1,fun s hs => hs.1.meet Z ⟨hf,?_⟩ ha⟩
  intro i b hb
  obtain ⟨p,hp,_,he⟩ := hB i b hb
  have e : p = h := Z.ext fun x => (hp x).trans (hh x).symm
  subst p
  exact he s hs

end IU.SmallTests
