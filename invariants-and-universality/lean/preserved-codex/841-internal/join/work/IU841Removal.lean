import IU841Null
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y v : M}

variable {A B C a b c : M}

theorem restrict (h : d.Inputs K) (A D : M) (la : d.finite A) (_sd : sub D d.Y) :
    ∃ S, d.finite S ∧ Data.restrictOff A S D := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h.zf
  have N := allNamed h.zf d.Y
  have F := z.fullField d.Y
  obtain ⟨b,eb⟩ := z.sep d.Y (fun i => ¬ IU842.e i D) (by fm)
  obtain ⟨m,cm⟩ := toCuts h N la.1
  have lm := (cm.law h F).mp la
  obtain ⟨n,ln,en⟩ := z.restrictLaw lm (show IU842.sub b d.Y from fun _ t => ((eb _).mp t).1)
  obtain ⟨S,cn⟩ := fromCuts h N ln.1
  refine ⟨S,(cn.law h F).mpr ln,?_⟩
  intro a v av
  have ay := (apTyped cn.code.1 av).1
  have ev := cutMassAt h cn ln av
  rw [en _ ay] at ev
  refine ⟨z.meetSet a b,?_,cm.backward h (z.atMass lm ((z.meetLeft a b).trans ay)) ev⟩
  intro i
  exact (z.meetDef _ _ _).trans ⟨fun t => ⟨t.1,((eb _).mp t.2).2⟩,
    fun t => ⟨t.1,(eb _).mpr ⟨ay _ t.1,t.2⟩⟩⟩

theorem plusLaws (h : d.Inputs K)
    (ca : Coupled d (IU842.allY d.Y) A a) (cb : Coupled d (IU842.allY d.Y) B b)
    (cc : Coupled d (IU842.allY d.Y) C c)
    (la : IU842.law d.z d.w (IU842.allY d.Y) a)
    (lb : IU842.law d.z d.w (IU842.allY d.Y) b)
    (lc : IU842.law d.z d.w (IU842.allY d.Y) c)
    (e : ∀ t, sub t d.Y → IU842.mass (zf842 h.zf) a t + IU842.mass (zf842 h.zf) b t =
      IU842.mass (zf842 h.zf) c t) : d.plusLaw A B C := by
  intro t p q r tp tq tr
  apply (matchPlus h (cutMassAt h ca la tp) (cutMassAt h cb lb tq)
    (cutMassAt h cc lc tr)).mpr
  rw [← e t (apTyped ca.code.1 tp).1]
  exact Mass.sum _ _

theorem addRep (h : d.Inputs K) (A B : M) (ra : d.represented A) (rb : d.represented B) :
    ∃ T, d.represented T ∧ d.plusLaw A B T := by
  obtain ⟨P,f,g,c⟩ := chart h
  obtain ⟨q,mq,fq,_⟩ := quotient842 h c.space
  have N := allNamed h.zf d.Y
  obtain ⟨a,ca⟩ := toCuts h N ra.1.1
  obtain ⟨b,cb⟩ := toCuts h N rb.1.1
  have ma := (rep842 h c mq).mpr ((ca.rep h).mp ra)
  have mb := (rep842 h c mq).mpr ((cb.rep h).mp rb)
  obtain ⟨t,rt,et⟩ := (zf842 h.zf).sumRep (ad842 h.zf h.ad) c.space fq ma mb
  obtain ⟨T,ct⟩ := fromCuts h N rt.1.1
  exact ⟨T,(ct.rep h).mpr ((rep842 h c mq).mp rt),plusLaws h ca cb ct ma.1 mb.1 rt.1
    (fun u uy => (et u uy).symm)⟩

theorem subtract (h : d.Inputs K) (S R : M) (ls : d.finite S) (lr : d.finite R)
    (rs : below R S) : ∃ P, d.finite P ∧ d.plusLaw R P S := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h.zf
  have N := allNamed h.zf d.Y
  have F := z.fullField d.Y
  obtain ⟨s,cs⟩ := toCuts h N ls.1
  obtain ⟨r,cr⟩ := toCuts h N lr.1
  have sl := (cs.law h F).mp ls
  have rl := (cr.law h F).mp lr
  have diff : ∀ a, ∃ v : Money h.zf, sub a d.Y → IU842.mass z r a + v = IU842.mass z s a := by
    intro a
    by_cases ay : sub a d.Y
    · obtain ⟨v,e⟩ := cashSub h.zf (IU842.mass z r a) (IU842.mass z s a)
        ((cr.order h cs).mp rs a _ _ (z.atMass rl ay) (z.atMass sl ay))
      exact ⟨v,fun _ => e⟩
    · exact ⟨0,fun t => (ay t).elim⟩
  let v (a : M) := (diff a).choose
  have eq (a : M) (ay : sub a d.Y) : IU842.mass z r a + v a = IU842.mass z s a :=
    (diff a).choose_spec ay
  let D (a t : M) := ∃ x y, IU842.G r a x ∧ IU842.G s a y ∧ IU842.cut d.z d.w t ∧
    IU842.plus d.z d.w x t y
  have vd : ∀ a, IU842.sub a d.Y → ∀ t, D a t ↔ t = (v a).val := by
    intro a ay t
    constructor
    · rintro ⟨x,y,rx,sy,ct,p⟩
      rw [← z.valMass rl rx,← z.valMass sl sy] at p
      have e : IU842.mass z r a + (⟨t,ct⟩ : Money h.zf) = IU842.mass z s a :=
        Mass.ext (z.plusUnique (Mass.sum _ _) p)
      exact congrArg Mass.val (add_left_cancel (e.trans (eq a ay).symm))
    · rintro rfl
      refine ⟨_,_,z.atMass rl ay,z.atMass sl ay,(v a).ok,?_⟩
      rw [← eq a ay]
      exact Mass.sum _ _
  obtain ⟨p,lp,ep⟩ := z.existsLaw d.Y D (by fm) v vd (by
    have t := eq d.z (fun _ x => (z.empty _ x).elim)
    rw [z.massZero rl,z.massZero sl,zero_add] at t
    exact t) (by
      intro a b c ay by' cy dj un
      apply add_left_cancel (a := IU842.mass z r c)
      rw [eq c cy,← z.massSplit rl ay by' cy dj un,← z.massSplit sl ay by' cy dj un,
        add_add_add_comm,eq a ay,eq b by']) (by
      intro f a ff ua gr ay u ub
      apply le_of_add_le_add_left (a := IU842.mass z r a)
      rw [eq a ay]
      apply z.limitLe sl ff ua gr ay
      intro i b ib
      rw [← eq b (ff.typed ib).2]
      exact add_le_add (z.massMono rl (fun x xb =>
        (ua x).mpr ⟨_,_,(ff.typed ib).1,ib,xb⟩) ay) (ub _ _ ib))
  obtain ⟨P,cp⟩ := fromCuts h N lp.1
  exact ⟨P,(cp.law h F).mpr lp,plusLaws h cr cp cs rl lp sl
    (fun a ay => by rw [ep a ay,eq a ay])⟩
end
end IU841.Link
