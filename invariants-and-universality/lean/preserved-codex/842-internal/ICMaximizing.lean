import ICImage

namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k m n f g p q u v t s r A C X Y L K M : V}
def approximate (z w Y m n q S F i K : V) :=
  ∃ j x y v a b, succ i j ∧ G F i x ∧ G F j y ∧ imageScore z w Y m n q K v ∧
    plus z w S y a ∧ plus z w v x b ∧ sub a b

def imageSequence (w C Y q g f : V) :=
  fn g (N w) (compact w C) ∧ fn f (N w) (allY Y) ∧
    ∀ i K a, G g i K → G f i a → image q K a

noncomputable section
namespace ZF
variable (h : ZF z w)
include h

theorem imageSup (_cantor : ∀ x, e x C ↔ sub x w)
    (fq : fn q (members C) (members Y))
    (lm : law z w (allY Y) m) (ln : law z w (allY Y) n) :
    ∃ S : Mass h, (∀ K a, compact w C K → image q K a → h.score Y m n a ≤ S) ∧
      ∀ i : NN h, ∃ K a, compact w C K ∧ image q K a ∧
        S + i.next.fee ≤ h.score Y m n a + i.fee := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨B,hB⟩ := h.compactSet C
  obtain ⟨R,hR⟩ := h.repl B (imageScore z w Y m n q) (by fm) (by
    intro K _
    obtain ⟨a,im,_⟩ := h.imageExists fq K
    exact ⟨_,(h.imageScoreIff fq lm ln im).mpr rfl,fun _ t =>
      (h.imageScoreIff fq lm ln im).mp t⟩)
  have ins {K a : V} (ck : compact w C K) (im : image q K a) :
      e (h.score Y m n a).val R :=
    (hR _).mpr ⟨K,(hB _).mpr ck,(h.imageScoreIff fq lm ln im).mpr rfl⟩
  have ok (t : V) (tr : e t R) : cut z w t ∧ sub t (mass h m Y + mass h n Y).val := by
    obtain ⟨K,_,kt⟩ := (hR _).mp tr
    obtain ⟨a,im,_⟩ := h.imageExists fq K
    rw [(h.imageScoreIff fq lm ln im).mp kt]
    exact ⟨(h.score Y m n a).ok,h.scoreBound lm ln (imageSub fq im)⟩
  obtain ⟨a,im,_⟩ := h.imageExists fq z
  obtain ⟨S,sup⟩ := h.supMass R _ ok
  refine ⟨S,fun _ _ ck im t gt => (sup _).mpr ⟨_,ins ck im,gt⟩,?_⟩
  intro i
  obtain ⟨u,ur,ne⟩ := h.nearSup S sup (fun _ r => (ok _ r).1)
    ⟨_,ins (h.emptyCompact C) im⟩ (NN.feeLt (NN.nextGt i))
  obtain ⟨K,kb,ku⟩ := (hR _).mp ur
  obtain ⟨a',im',_⟩ := h.imageExists fq K
  have eq : u = h.score Y m n a' := Mass.ext ((h.imageScoreIff fq lm ln im').mp ku)
  exact ⟨K,a',(hB _).mp kb,im',eq ▸ ne⟩

theorem approxIff (fq : fn q (members C) (members Y)) (lm : law z w (allY Y) m)
    (ln : law z w (allY Y) n) (S : Mass h) (ff : fn f (N w) (cut z w))
    (pf : ∀ i : NN h, G f i.val i.fee.val) (i : NN h) (im : image q K a) :
    approximate z w Y m n q S.val f i.val K ↔
    S + i.next.fee ≤ h.score Y m n a + i.fee := by
  constructor
  · rintro ⟨j,x,y,v,u,b,ij,ix,jy,kv,pu,pb,ub⟩
    have eq := h.uniqueSucc ij i.step
    subst j
    rw [ff.unique jy (pf i.next) i.next.nat] at pu
    rw [ff.unique ix (pf i) i.nat,(h.imageScoreIff fq lm ln im).mp kv] at pb
    rw [h.plusUnique pu (Mass.sum S i.next.fee),
      h.plusUnique pb (Mass.sum (h.score Y m n a) i.fee)] at ub
    exact ub
  · exact fun le => ⟨_,_,_,_,_,_,i.step,pf i,pf i.next,
      (h.imageScoreIff fq lm ln im).mpr rfl,Mass.sum _ _,Mass.sum _ _,le⟩

theorem imageSeqExists (fq : fn q (members C) (members Y))
    (fg : fn g (N w) (compact w C)) : ∃ f, imageSequence w C Y q g f := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨f,ff,pf⟩ := h.assign w (fun i a => ∃ K, G g i K ∧ image q K a)
    (by fm) (allY Y) (by
      intro i ni
      obtain ⟨K,ik⟩ := fg.val ni
      obtain ⟨a,im,uniq⟩ := h.imageExists fq K
      refine ⟨a,⟨K,ik,im⟩,?_⟩
      rintro b ⟨L,il,lb⟩
      rw [fg.unique il ik ni] at lb
      exact uniq b lb) (fun _ _ _ ⟨_,_,im⟩ => imageSub fq im)
  refine ⟨f,fg,ff,?_⟩
  intro i K a ik ia
  obtain ⟨ni,L,il,im⟩ := (pf _ _).mp ia
  exact fg.unique il ik ni ▸ im

set_option maxHeartbeats 800000 in
theorem maximizing (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (fq : fn q (members C) (members Y)) (lm : law z w (allY Y) m)
    (ln : law z w (allY Y) n) (lift' : lifted z w C Y q m M) :
    ∃ (S : Mass h) (g f : V), imageSequence w C Y q g f ∧
      (∀ a, sub a Y → h.score Y m n a ≤ S) ∧
      ∀ (i : NN h) a, G f i.val a → S + i.next.fee ≤ h.score Y m n a + i.fee := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨S,bound,near⟩ := h.imageSup cantor fq lm ln
  obtain ⟨F,fF,pF⟩ := h.feeSeries
  obtain ⟨B,hB⟩ := h.compactSet C
  obtain ⟨T,_,pT⟩ := h.relSet w B (approximate z w Y m n q S.val F) (by fm)
  obtain ⟨g,fg,pg⟩ := h.choiceCompact ad cantor T (by
    intro i ni
    let j : NN h := ⟨i,ni⟩
    obtain ⟨K,a,ck,im,ap⟩ := near j
    exact ⟨K,ck,(pT _ _).mpr ⟨ni,(hB _).mpr ck,(h.approxIff fq lm ln S fF pF j im).mpr ap⟩⟩)
  obtain ⟨f,seq'⟩ := h.imageSeqExists fq fg
  refine ⟨S,g,f,seq',fun _ ay => h.compactComparison ad cantor fq lm ln lift' ay S bound,?_⟩
  intro i a ia
  obtain ⟨K,ik⟩ := fg.val i.nat
  exact (h.approxIff fq lm ln S fF pF i (seq'.2.2 _ _ _ ik ia)).mp ((pT _ _).mp (pg _ _ ik)).2.2
end ZF
end
end IU842
