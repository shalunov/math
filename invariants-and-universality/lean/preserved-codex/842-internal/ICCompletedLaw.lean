import ICHulls
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k l m f g p q u v t s r A C D H K : V}

def completion (z w C m M : V) :=
  law z w (allY C) M ∧ ∀ A r, G M A r → brackets m A r

namespace ZF
variable (h : ZF z w)
include h

theorem hullsIncreasing (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (lm : law z w (bor w C) m) (ff : fn f (N w) (allY C)) (gr : growing f) :
    ∃ g, fn g (N w) (bor w C) ∧ growing g ∧
      ∀ i a b, G f i a → G g i b → sub a b ∧ ∀ r, brackets m a r → G m b r := by
  have F := h.borelField C
  obtain ⟨s,fs,hs⟩ := h.uniformHulls ad cantor lm ff
  obtain ⟨g,fg,pg⟩ := h.tailGraph F fs
  refine ⟨g,fg,?_,?_⟩
  · intro i j a b ij ia jb x xa
    have ss := h.transNat (fg.typed jb).1 i ij
    exact (((pg _ _).mp jb).2 x).mpr fun k v nk jk kv =>
      (((pg _ _).mp ia).2 x).mp xa k v nk (ss.trans jk) kv
  · intro i a b ia ib
    have ni := (ff.typed ia).1
    have ab : sub a b := by
      intro t ta
      apply (((pg _ _).mp ib).2 _).mpr
      intro j v nj ij jv
      obtain ⟨u,ju⟩ := ff.val nj
      apply (hs _ _ _ ju jv).1
      rcases h.tri ni nj with lt|eq|gt
      · exact gr _ _ _ _ lt ia ju _ ta
      · subst j; exact ff.unique ia ju ni ▸ ta
      · exact (h.irreflexive j (ij _ gt)).elim
    refine ⟨ab,?_⟩
    rintro r ⟨v,w',vr,wr,va,aw⟩
    obtain ⟨u,iu⟩ := fs.val ni
    obtain ⟨l,bl⟩ := lm.1.val (fg.typed ib).2
    have bu : sub b u := fun t tb => (((pg _ _).mp ib).2 _).mp tb i u ni (.refl _) iu
    have ur := (hs _ _ _ ia iu).2 r ⟨v,w',vr,wr,va,aw⟩
    exact h.antisymm (h.lawMono F lm bl ur bu) (h.lawMono F lm vr bl (va.trans ab)) ▸ bl

theorem completedLaw (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (lm : law z w (bor w C) m) : ∃ M, completion z w C m M := by
  have : Nonempty V := ⟨z⟩
  have F := h.borelField C
  obtain ⟨M,fm',pm⟩ := h.assignOn (X := allY C) (h.pow C) (brackets m) (by fm)
    (cut z w) (by
      intro a ac
      obtain ⟨r,br⟩ := h.rawBrackets ad cantor lm ac
      exact ⟨r,br,fun _ v => h.antisymm (h.bracketMono lm v br (.refl _))
        (h.bracketMono lm br v (.refl _))⟩)
    (fun _ _ _ ⟨_,_,t,_⟩ => (lm.1.typed t).2)
  have br {a b : V} (ab : G M a b) := ((pm _ _).mp ab).2
  refine ⟨M,⟨fm',?_,?_,?_⟩,fun _ _ t => br t⟩
  · exact (pm _ _).mpr ⟨fun _ t => (h.empty _ t).elim,z,z,lm.2.1,lm.2.1,.refl _,.refl _⟩
  · exact fun _ _ _ _ _ _ a b c => h.bracketAdd lm (br a) (br b) (br c)
  · intro f a r ff ua ar gr t
    constructor
    · intro tr
      obtain ⟨g,fg,gg,pg⟩ := h.hullsIncreasing ad cantor lm ff gr
      obtain ⟨b,db,ub⟩ := F.unions g fg
      obtain ⟨s,bs⟩ := lm.1.val db
      have ab : sub a b := by
        intro v va
        obtain ⟨i,c,ni,ic,vc⟩ := (ua _).mp va
        obtain ⟨d,id'⟩ := fg.val ni
        exact (ub _).mpr ⟨i,d,ni,id',(pg _ _ _ ic id').1 _ vc⟩
      have rs := h.bracketMono lm (br ar) (show brackets m b s from
        ⟨b,b,bs,bs,.refl _,.refl _⟩) ab
      obtain ⟨i,d,l,id',dl,tl⟩ := (lm.2.2.2 _ _ _ fg ub bs gg t).mp (rs t tr)
      obtain ⟨c,ic⟩ := ff.val (fg.typed id').1
      obtain ⟨u,cu⟩ := fm'.val (ff.typed ic).2
      have du := (pg _ _ _ ic id').2 _ (br cu)
      exact ⟨i,c,u,ic,cu,lm.1.unique dl du (fg.typed id').2 ▸ tl⟩
    · rintro ⟨i,b,s,ib,bs,ts⟩
      exact h.bracketMono lm (br bs) (br ar)
        (fun _ tb => (ua _).mpr ⟨i,b,(ff.typed ib).1,ib,tb⟩) _ ts

theorem completionBorel {M : V} (lm : law z w (bor w C) m)
    (cm : completion z w C m M) (ar : G m a r) : G M a r := by
  obtain ⟨s,as'⟩ := cm.1.1.val (lm.1.typed ar).1.1
  have br := cm.2 _ _ as'
  have rr : brackets m a r := ⟨a,a,ar,ar,.refl _,.refl _⟩
  exact h.antisymm (h.bracketMono lm br rr (.refl _)) (h.bracketMono lm rr br (.refl _)) ▸ as'

theorem allRegular (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (lm : law z w (allY C) m) (ar : G m a r) (t : V) (tr : e t r) :
    ∃ K s, compact w C K ∧ sub K a ∧ G m K s ∧ e t s := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨B,hB,_⟩ := h.borelSet C
  obtain ⟨M,fm',pm⟩ := h.assignOn (X := bor w C) ⟨B,hB⟩ (G m) (by fm)
    (cut z w) (fun _ t => lm.1.2 _ t.1) (fun _ _ _ t => (lm.1.typed t).2)
  have restrict {a r : V} (t : G M a r) := ((pm _ _).mp t).2
  have law' : law z w (bor w C) M := by
    refine ⟨fm',(pm _ _).mpr ⟨h.compactBorel (h.emptyCompact C),lm.2.1⟩,
      fun _ _ _ _ _ _ u v w => lm.2.2.1 _ _ _ _ _ _ (restrict u) (restrict v) (restrict w),?_⟩
    intro f b v ff ub bv gr t
    rw [lm.2.2.2 _ _ _ (ff.toRange fun _ t => t.1) ub (restrict bv) gr t]
    exact ⟨fun ⟨i,b,x,ib,bx,tx⟩ => ⟨i,b,x,ib,(pm _ _).mpr ⟨(ff.typed ib).2,bx⟩,tx⟩,
      fun ⟨i,b,x,ib,bx,tx⟩ => ⟨i,b,x,ib,restrict bx,tx⟩⟩
  obtain ⟨v,b,c,bv,cv,ba,ac⟩ := h.rawBrackets ad cantor law' (lm.1.typed ar).1
  have F := h.fullField C
  have vr := h.antisymm (h.lawMono F lm (restrict bv) ar ba)
    (h.lawMono F lm ar (restrict cv) ac)
  subst v
  obtain ⟨K,s,k,ka,ks,ts⟩ := h.rawInnerRegular ad cantor law'
    (show brackets M a r from ⟨b,c,bv,cv,ba,ac⟩) _ tr
  exact ⟨K,s,k,ka,restrict ks,ts⟩
end ZF
end IU842
