import ICIntervals

namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k m n f g p q u v t s r A C X Y L K M : V}

noncomputable section
namespace ZF
variable (h : ZF z w)
include h

theorem finiteBest (lm : law z w (allY Y) m) (ln : law z w (allY Y) n)
    (S : Mass h) (ub : ∀ u, sub u Y → h.score Y m n u ≤ S)
    (ff : fn f (N w) (allY Y))
    (near : ∀ (j : NN h) a, G f j.val a → S + j.next.fee ≤ h.score Y m n a + j.fee)
    (i j : NN h) (ij : i ≤ j) (sa : span f i.val j.val a) :
    S + j.next.fee ≤ h.score Y m n a + i.fee := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨T,pt⟩ := h.testDeficit lm ln S i.fee
  have sing {v : V} (s : span f i.val i.val v) : G T i.val v := by
    obtain ⟨u,iu⟩ := ff.val i.nat
    have eq := h.spanSingleton ff iu s
    subst u
    exact (pt i v (spanSub ff s)).mpr (near i _ iu)
  let P := fun n => sub i.val n → ∀ b, span f i.val n b → G T n b
  have hs := h.induct P (by fm) (by
    intro iz b sb
    have iz' := h.antisymm iz (fun _ s => (h.empty _ s).elim)
    have eq' := congrArg (fun k => span f i.val k b) iz'.symm
    exact (congrArg (fun k => G T k b) iz').mp (sing (eq'.mp sb))) (by
    intro l k nl lk ih ik b sb
    by_cases eq : i.val = k
    · rw [← eq] at sb ⊢; exact sing sb
    have il : sub i.val l := by
      rcases h.tri i.nat (h.nextMem nl lk) with lt|eq'|gt
      · rcases (lk _).mp lt with lt'|eq'
        · exact h.transNat nl _ lt'
        · rw [eq']; exact .refl _
      · exact (eq eq').elim
      · exact (h.irreflexive k (ik _ gt)).elim
    obtain ⟨a,pa,_⟩ := h.spanExists ff i.val l
    let r : NN h := ⟨l,nl⟩
    have la := (pt r a (spanSub ff pa)).mp (ih il a pa)
    have eqk := h.uniqueSucc lk r.step
    subst k
    obtain ⟨c,kc⟩ := ff.val r.next.nat
    have un := h.spanStep ff il lk pa kc sb
    exact (pt r.next _ (spanSub ff sb)).mpr (h.sumDeficit lm ln S ub (spanSub ff pa)
      (ff.typed kc).2 un la (near r.next _ kc)))
  exact (pt j a (spanSub ff sa)).mp (hs _ j.nat ij a sa)

theorem stretch (ff : fn f (N w) (allY Y)) (ni : N w i) :
    ∃ g, fn g (N w) (allY Y) ∧ ∀ j b, G g j b →
      ∃ k, N w k ∧ sub i k ∧ ((sub i j ∧ k = j) ∨ (¬sub i j ∧ k = i)) ∧ span f i k b := by
  have : Nonempty V := ⟨z⟩
  let P := fun j b => (sub i j ∧ span f i j b) ∨ (¬sub i j ∧ span f i i b)
  obtain ⟨g,fg,pg⟩ := h.assign w P (by fm) (allY Y) (by
    intro j _
    by_cases ij : sub i j
    · simpa [P,ij] using h.spanExists ff i j
    · simpa [P,ij] using h.spanExists ff i i)
    (by rintro _ _ _ (⟨_,s⟩|⟨_,s⟩) <;> exact spanSub ff s)
  refine ⟨g,fg,?_⟩
  intro j b jb
  obtain ⟨nj,hj⟩ := (pg _ _).mp jb
  rcases hj with ⟨ij,s⟩|⟨ij,s⟩
  · exact ⟨j,nj,ij,.inl ⟨ij,rfl⟩,s⟩
  · exact ⟨i,ni,.refl _,.inr ⟨ij,rfl⟩,s⟩

theorem tailBest (lm : law z w (allY Y) m) (ln : law z w (allY Y) n)
    (S : Mass h) (ub : ∀ u, sub u Y → h.score Y m n u ≤ S)
    (ff : fn f (N w) (allY Y))
    (near : ∀ (j : NN h) a, G f j.val a → S + j.next.fee ≤ h.score Y m n a + j.fee)
    (i : NN h) (ta : tail w f i.val a) :
    S ≤ h.score Y m n a + i.fee := by
  obtain ⟨g,fg,pg⟩ := h.stretch ff i.nat
  have gr : growing g := by
    intro j k b c jk jb kc x xb
    obtain ⟨r,_,ir,hj,br⟩ := pg _ _ jb
    obtain ⟨s,_,is',hk,cs⟩ := pg _ _ kc
    have rs : sub r s := by
      rcases hj with ⟨ij,rfl⟩|⟨_,rfl⟩
      · have ss := h.transNat (fg.typed kc).1 _ jk
        rw [(hk.resolve_right fun a => a.1 (ij.trans ss)).2]
        exact ss
      · exact is'
    obtain ⟨l,d,il,lr,ld,xd⟩ := (br x).mp xb
    exact (cs _).mpr ⟨l,d,il,lr.trans rs,ld,xd⟩
  have ua : unionSeq w g a := by
    intro x
    rw [ta]
    constructor
    · rintro ⟨j,b,nj,ij,jb,xb⟩
      obtain ⟨c,jc⟩ := fg.val nj
      obtain ⟨r,_,_,e',cs⟩ := pg _ _ jc
      rw [(e'.resolve_right fun a => a.1 ij).2] at cs
      exact ⟨j,c,nj,jc,(cs _).mpr ⟨j,b,ij,.refl _,jb,xb⟩⟩
    · rintro ⟨j,c,_,jc,xc⟩
      obtain ⟨_,_,_,_,cs⟩ := pg _ _ jc
      obtain ⟨k,b,ik,_,kb,xb⟩ := (cs _).mp xc
      exact ⟨k,b,(ff.typed kb).1,ik,kb,xb⟩
  have ay : sub a Y := by
    intro x xa
    obtain ⟨_,_,_,_,kb,xb⟩ := (ta _).mp xa
    exact (ff.typed kb).2 _ xb
  apply h.scoreUnion lm ln fg ua gr ay
  intro j b jb
  obtain ⟨r,nr,ir,_,br⟩ := pg _ _ jb
  exact (le_add_of_nonneg_right (Mass.nn _)).trans
    (h.finiteBest lm ln S ub ff near i ⟨r,nr⟩ ir br)

theorem tails (ff : fn f (N w) (allY Y)) :
    ∃ g, fn g (N w) (allY Y) ∧ shrinking g ∧ ∀ i a, G g i a → tail w f i a := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨g,fg,pg⟩ := h.assign w (tail w f) (by fm) (allY Y) (by
    intro i _
    obtain ⟨a,ha⟩ := h.sep Y (fun t => ∃ k b, N w k ∧ sub i k ∧ G f k b ∧ e t b) (by fm)
    have sa : tail w f i a := fun t => (ha _).trans (and_iff_right_of_imp
      fun ⟨_,_,_,_,kb,tb⟩ => (ff.typed kb).2 _ tb)
    exact ⟨a,sa,fun _ t => h.ext fun x => (t x).trans (sa x).symm⟩) (by
      intro _ _ _ sa t ta
      obtain ⟨_,_,_,_,kb,tb⟩ := (sa t).mp ta
      exact (ff.typed kb).2 _ tb)
  refine ⟨g,fg,?_,fun _ _ u => ((pg _ _).mp u).2⟩
  intro i j a b ij ia jb t tb
  obtain ⟨k,c,nk,jk,kc,tc⟩ := (((pg _ _).mp jb).2 t).mp tb
  exact (((pg _ _).mp ia).2 t).mpr ⟨k,c,nk,(h.transNat (fg.typed jb).1 _ ij).trans jk,kc,tc⟩
end ZF
end
end IU842
