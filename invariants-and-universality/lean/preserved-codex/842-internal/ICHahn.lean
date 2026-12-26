import ICLimsup

namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k m n f g p q u v t s r A C X Y L K M : V}

def hahn (Y m n a : V) := sub a Y ∧
  ∀ b r s, G m b r → G n b s → (sub b a → sub s r) ∧ (disjoint a b → sub r s)
def hahnCode (w C Y q m n g : V) :=
  ∃ f a, imageSequence w C Y q g f ∧ limsup w f a ∧ hahn Y m n a

noncomputable section
namespace ZF
variable (h : ZF z w)
include h

theorem hahnNeg (lm : law z w (allY Y) m) (ln : law z w (allY Y) n)
    (ma : maximizer z w Y m n a) (by' : sub b Y) (dj : disjoint a b) :
    mass h m b ≤ mass h n b := by
  obtain ⟨ay,best⟩ := (h.maximizerIff lm ln).mp ma
  obtain ⟨c,un⟩ := h.union a b
  have cy : sub c Y := fun _ tc => ((un _).mp tc).elim (ay _) (by' _)
  have split := h.massSplit lm ay by' cy (fun i ia ib => dj i ib ia) un
  have un' (i : V) : e i (h.remove Y a) ↔ e i b ∨ e i (h.remove Y c) := by
    have o := by' i
    have e := dj i
    rw [h.remDef,h.remDef,un]
    tauto
  have rem := h.massSplit ln by' (h.remSub _ _) (h.remSub _ _)
    (fun i ib ic => ((h.remDef _ _ _).mp ic).2 ((un _).mpr (.inr ib))) un'
  have le := best c cy
  unfold score at le
  rw [← split,← rem,add_assoc,add_le_add_iff_left,add_le_add_iff_right] at le
  exact le

theorem hahnPos (lm : law z w (allY Y) m) (ln : law z w (allY Y) n)
    (ma : maximizer z w Y m n a) (ba : sub b a) :
    mass h n b ≤ mass h m b := by
  obtain ⟨ay,best⟩ := (h.maximizerIff lm ln).mp ma
  have by' := ba.trans ay
  have cy := (h.remSub a b).trans ay
  have un (i : V) : e i a ↔ e i (h.remove a b) ∨ e i b := by
    have u := ba i
    rw [h.remDef]; tauto
  have split := h.massSplit lm cy by' ay
    (fun i ic ib => ((h.remDef _ _ _).mp ic).2 ib) un
  have un' (i : V) : e i (h.remove Y (h.remove a b)) ↔ e i b ∨ e i (h.remove Y a) := by
    have o := by' i
    rw [h.remDef,h.remDef,h.remDef]; tauto
  have rem := h.massSplit ln by' (h.remSub _ _) (h.remSub _ _)
    (fun i ib ic => ((h.remDef _ _ _).mp ic).2 (ba i ib)) un'
  have le := best _ cy
  unfold score at le
  rw [← split,← rem,add_assoc (mass h m (h.remove a b)) (mass h m b),
    add_le_add_iff_left,add_le_add_iff_right] at le
  exact le

theorem hahnOfMax (lm : law z w (allY Y) m) (ln : law z w (allY Y) n)
    (ma : maximizer z w Y m n a) : hahn Y m n a := by
  refine ⟨ma.1,?_⟩
  intro b r s br bs
  rw [← h.valMass lm br,← h.valMass ln bs]
  exact ⟨h.hahnPos lm ln ma,h.hahnNeg lm ln ma (lm.1.typed br).1⟩

theorem hahnExists (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (fq : fn q (members C) (members Y)) (rm : rep z w C Y q m)
    (ln : law z w (allY Y) n) : ∃ a, hahn Y m n a := by
  obtain ⟨_,_,a,_,_,ma⟩ := h.hahnCoded ad cantor fq rm ln
  exact ⟨a,h.hahnOfMax rm.1 ln ma⟩

theorem decodedUnique {g f f' a b : V} (im : imageSequence w C Y q g f)
    (im' : imageSequence w C Y q g f') (li : limsup w f a) (li' : limsup w f' b) :
    a = b := by
  have eq : f = f' := by
    apply h.fnExt im.2.1 im'.2.1
    intro i t it
    have ni := (im.2.1.typed it).1
    obtain ⟨K,ik⟩ := im.1.val ni
    obtain ⟨s,is'⟩ := im'.2.1.val ni
    have st : s = t := h.ext fun y =>
      (im'.2.2 _ _ _ ik is' y).trans (im.2.2 _ _ _ ik it y).symm
    exact st ▸ is'
  subst f'
  exact h.ext fun t => (li t).trans (li' t).symm

theorem hahnSequence (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (fq : fn q (members C) (members Y))
    (fm' : fn f (N w) (rep z w C Y q)) (gn : fn g (N w) (law z w (allY Y))) :
    ∃ P, fn P (N w) (allY Y) ∧ ∀ i a m n, G P i a → G f i m → G g i n → hahn Y m n a := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨S,hS⟩ := h.functionsNamed (.ofSet w) (h.compactSet C)
  let F := fun i u => ∃ m n, G f i m ∧ G g i n ∧ hahnCode w C Y q m n u
  obtain ⟨R,_,pR⟩ := h.relSet w S F (by fm)
  obtain ⟨v,fv,pv⟩ := h.choiceCoded ad cantor
    (h.codedSequence cantor (h.compactSet C) (h.compactCoded cantor)) R (by
      intro i ni
      obtain ⟨m,im⟩ := fm'.val ni
      obtain ⟨n,in'⟩ := gn.val ni
      have rm := (fm'.typed im).2
      have ln := (gn.typed in').2
      obtain ⟨d,b,a,seq',li,ma⟩ := h.hahnCoded ad cantor fq rm ln
      exact ⟨d,seq'.1,(pR _ _).mpr ⟨ni,(hS _).mpr seq'.1,m,n,im,in',b,a,seq',li,
        h.hahnOfMax rm.1 ln ma⟩⟩)
  let E := fun i a => ∃ u b, G v i u ∧ imageSequence w C Y q u b ∧ limsup w b a
  have test {i a m n : V} (im : G f i m) (in' : G g i n) (ia : E i a) :
      hahn Y m n a := by
    obtain ⟨u,b,iu,seq',li⟩ := ia
    obtain ⟨ni,_,m',n',im',in'',b',a',seq'',li',ha⟩ :=
      (pR _ _).mp (pv _ _ iu)
    rw [fm'.unique im' im ni,gn.unique in'' in' ni,h.decodedUnique seq'' seq' li' li] at ha
    exact ha
  obtain ⟨P,fp,pp⟩ := h.assign w E (by fm) (allY Y) (by
    intro i ni
    obtain ⟨u,iu⟩ := fv.val ni
    obtain ⟨_,_,_,_,_,_,b,a,seq',li,_⟩ := (pR _ _).mp (pv _ _ iu)
    refine ⟨a,⟨u,b,iu,seq',li⟩,?_⟩
    rintro a' ⟨u',b',iu',seq'',li'⟩
    rw [fv.unique iu' iu ni] at seq''
    exact h.decodedUnique seq'' seq' li' li) (by
      intro i a ni ia
      obtain ⟨m,im⟩ := fm'.val ni
      obtain ⟨n,in'⟩ := gn.val ni
      exact (test im in' ia).1)
  exact ⟨P,fp,fun _ _ _ _ ia im in' => test im in' ((pp _ _).mp ia).2⟩

end ZF
end
end IU842
