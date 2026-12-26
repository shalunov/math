import ICDominate
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k m n f g p q u v t s r A B C X Y L K M R : V}

def sameCyl (w C m n : V) :=
  ∀ i x a r s, N w i → cyl C i x a → G m a r → G n a s → r = s
def disagreement (K m n i : V) :=
  ∃ x a r s, cyl K i x a ∧ G m a r ∧ G n a s ∧ r ≠ s
def surround (C K i a : V) :=
  ∀ x, e x a ↔ e x C ∧ ∃ y, e y K ∧ agrees i x y
noncomputable section
namespace ZF
variable (h : ZF z w)
include h

theorem agreeLevel (cantor : ∀ x, e x C ↔ sub x w)
    (lm : law z w (allY C) m) (ln : law z w (allY C) n)
    (eq : sameCyl w C m n) (ni : N w i) (kc : sub K C)
    (invar : ∀ x y, e x K → e y C → agrees i x y → e y K) :
    mass h m K = mass h n K := by
  have : Nonempty V := ⟨z⟩
  by_contra no
  have first : disagreement K m n z := ⟨z,K,_,_,h.cylEmpty _ _,h.atMass lm kc,h.atMass ln kc,
    fun e => no (Mass.ext e)⟩
  have change := h.induct (disagreement K m n) (by fm) first (by
    rintro j k nj jk ⟨x,t,r,s,ct,mt,nt,ne⟩
    obtain ⟨a,b,sb⟩ := h.sides cantor nj x
    obtain ⟨u,cu⟩ := h.cylExists K k a
    obtain ⟨v,cv⟩ := h.cylExists K k b
    have uc : sub u C := fun _ tu => kc _ ((cu _).mp tu).1
    have vc : sub v C := fun _ tv => kc _ ((cv _).mp tv).1
    have dj : ∀ i, e i u → ¬e i v := by
      intro y yu yv
      have ab := ((cu _).mp yu).2.trans ((cv _).mp yv).2.symm
      exact sb.2.2.2.2.1 ((ab j ((jk _).mpr (.inr rfl))).mpr sb.2.2.2.2.2)
    have un (y : V) : e y t ↔ e y u ∨ e y v := by
      obtain ⟨_,_,xa,xb,na,ib⟩ := sb
      rw [ct,cu,cv]
      constructor
      · rintro ⟨yk,xy⟩
        by_cases jy : e j y
        · exact .inr ⟨yk,fun p pk => ((jk _).mp pk).elim (xb.symm.trans xy p)
            (fun e => e.symm ▸ iff_of_true ib jy)⟩
        · exact .inl ⟨yk,fun p pk => ((jk _).mp pk).elim (xa.symm.trans xy p)
            (fun e => e.symm ▸ iff_of_false na jy)⟩
      · have ss : sub j k := fun _ n => (jk _).mpr (.inl n)
        rintro (⟨yk,ay⟩|⟨yk,by'⟩)
        · exact ⟨yk,xa.trans (ay.restrict ss)⟩
        · exact ⟨yk,xb.trans (by'.restrict ss)⟩
    by_contra fail
    have same {a x : V} (c : cyl K k x a) (ac : sub a C) :
        mass h m a = mass h n a :=
      Mass.ext (by by_contra ne'; exact fail ⟨x,a,_,_,c,h.atMass lm ac,h.atMass ln ac,ne'⟩)
    apply ne
    rw [← h.valMass lm mt,← h.valMass ln nt,← h.massSplit lm uc vc (lm.1.typed mt).1 dj un,
      ← h.massSplit ln uc vc (ln.1.typed nt).1 dj un,same cu uc,same cv vc])
  obtain ⟨x,t,r,s,ct,mt,nt,ne⟩ := change i ni
  by_cases ex : ∃ y, e y t
  · obtain ⟨y,yt⟩ := ex
    obtain ⟨yk,xy⟩ := (ct y).mp yt
    apply ne
    apply eq i x t r s ni _ mt nt
    intro l
    rw [ct]
    exact ⟨fun v => ⟨kc _ v.1,v.2⟩,fun v => ⟨invar _ _ yk v.1 (xy.symm.trans v.2),v.2⟩⟩
  · have tz : t = z := h.ext (fun a =>
      iff_of_false (fun at' => ex ⟨a,at'⟩) (h.empty a))
    subst t
    exact ne ((lm.1.unique mt lm.2.1 (lm.1.typed mt).1).trans
      (ln.1.unique ln.2.1 nt (ln.1.typed nt).1))

theorem agreeCompact (cantor : ∀ x, e x C ↔ sub x w)
    (lm : law z w (allY C) m) (ln : law z w (allY C) n)
    (eq : sameCyl w C m n) (kc : compact w C K) :
    mass h m K ≤ mass h n K := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨f,ff,pf⟩ := h.assign w (surround C K) (by fm) (allY C) (by
    intro i _
    obtain ⟨a,pa⟩ := h.sep C (fun x => ∃ y, e y K ∧ agrees i x y) (by fm)
    exact ⟨a,pa,fun _ v => h.ext fun t => (v _).trans (pa t).symm⟩)
    (fun _ _ _ v _ u => ((v _).mp u).1)
  have level {i a : V} (ia : G f i a) := ((pf _ _).mp ia).2
  have inc {i a : V} (ia : G f i a) : sub K a := fun x xk =>
    (level ia _).mpr ⟨kc.1 _ xk,x,xk,.refl _ _⟩
  have cap : capSeq w f K := by
    intro x
    refine ⟨fun xk _ _ _ ia => inc ia x xk,?_⟩
    intro all
    obtain ⟨a,za⟩ := ff.val h.zero
    have xc := (ff.typed za).2 _ (all _ _ h.zero za)
    by_contra no
    obtain ⟨_,b,ob,pb⟩ := id kc
    obtain ⟨i,ni,v⟩ := ob.2 x ((pb _).mpr ⟨xc,no⟩)
    obtain ⟨u,iu⟩ := ff.val ni
    obtain ⟨_,y,yk,xy⟩ := (level iu x).mp (all _ _ ni iu)
    exact ((pb _).mp (v y (kc.1 _ yk) xy)).2 yk
  have gr : shrinking f := by
    intro i j a b ij ia jb x xb
    obtain ⟨xc,y,yk,xy⟩ := (level jb _).mp xb
    exact (level ia _).mpr ⟨xc,y,yk,xy.restrict (h.transNat (ff.typed jb).1 _ ij)⟩
  apply h.continuityAbove (h.fullField C) ln ff cap gr (h.atMass ln kc.1) (mass h m K).ok
  intro i a r ia ar
  have ac := (ff.typed ia).2
  have e := h.agreeLevel cantor lm ln eq (ff.typed ia).1 ac (by
    intro x y xa yc xy
    obtain ⟨_,t,tk,xt⟩ := (level ia _).mp xa
    exact (level ia _).mpr ⟨yc,t,tk,xy.symm.trans xt⟩)
  rw [← h.valMass ln ar,← e]
  exact h.massMono lm (inc ia) ac

theorem cylDetermine (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (lm : law z w (allY C) m) (ln : law z w (allY C) n) (eq : sameCyl w C m n) :
    m = n := by
  have le {m n : V} (lm : law z w (allY C) m) (ln : law z w (allY C) n)
      (eq : sameCyl w C m n) (a : V) (ac : sub a C) : mass h m a ≤ mass h n a := by
    intro t ta
    obtain ⟨K,s,k,ka,ks,ts⟩ := h.allRegular ad cantor lm (h.atMass lm ac) t ta
    rw [← h.valMass lm ks] at ts
    exact ((h.agreeCompact cantor lm ln eq k).trans (h.massMono ln ka ac)) t ts
  exact h.lawEq lm ln fun a ac => le_antisymm (le lm ln eq a ac)
    (le ln lm (fun _ _ _ _ _ ni c r s => (eq _ _ _ _ _ ni c s r).symm) a ac)
end ZF
end
end IU842
