import ICScale
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k m n f g p q u v t s r A B C X Y L K M R : V}

noncomputable section
namespace ZF
variable (h : ZF z w)
include h

theorem meetExists (a b : V) : ∃ c, ∀ x, e x c ↔ e x a ∧ e x b := by
  have : Nonempty V := ⟨z⟩
  exact h.sep a (fun x => e x b) (by fm)
def meetSet (a b : V) := (h.meetExists a b).choose
theorem meetDef (a b x : V) : e x (h.meetSet a b) ↔ e x a ∧ e x b :=
  (h.meetExists a b).choose_spec x
theorem meetLeft (a b : V) : sub (h.meetSet a b) a :=
  fun _ t => ((h.meetDef _ _ _).mp t).1
theorem meetRight (a b : V) : sub (h.meetSet a b) b :=
  fun _ t => ((h.meetDef _ _ _).mp t).2
theorem meetFull (ba : sub b a) : h.meetSet a b = b :=
  h.ext fun _ => (h.meetDef _ _ _).trans (and_iff_right_of_imp (ba _))
theorem cutAlong (lm : law z w (allY X) m) (ax : sub a X) (b : V) :
    mass h m (h.meetSet a b) + mass h m (h.remove a b) = mass h m a := by
  apply h.massSplit lm ((h.meetLeft _ _).trans ax) ((h.remSub _ _).trans ax) ax
  · exact fun i t u => ((h.remDef _ _ _).mp u).2 (h.meetRight _ _ i t)
  · intro i; rw [h.meetDef,h.remDef]; tauto

theorem restrictLaw (lm : law z w (allY X) m) (bx : sub b X) :
    ∃ n, law z w (allY X) n ∧ ∀ a, sub a X → mass h n a = mass h m (h.meetSet a b) := by
  obtain ⟨q,fq,pq⟩ := h.idGraph (Y := members X) (.ofSet X) (fun _ t => t)
  obtain ⟨n,ln,pn⟩ := h.mapPart lm bx fq.1
  refine ⟨n,ln,?_⟩
  intro a ax
  apply Mass.ext
  apply h.valMass ln
  refine (pn _ _).mpr ⟨ax,_,?_,h.atMass lm ((h.meetLeft a b).trans ax)⟩
  intro i
  rw [h.meetDef]
  refine ⟨fun ⟨ia,ib⟩ => ⟨ib,i,(pq _ _).mpr ⟨ax _ ia,rfl⟩,ia⟩,?_⟩
  rintro ⟨ib,y,iy,ya⟩
  exact ⟨((pq _ _).mp iy).2.symm ▸ ya,ib⟩

theorem restrictRep (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (fq : fn q (members C) (members Y)) (rm : rep z w C Y q m) (by' : sub b Y) :
    ∃ n, rep z w C Y q n ∧ ∀ a, sub a Y → mass h n a = mass h m (h.meetSet a b) := by
  obtain ⟨lm,M,lM⟩ := (h.rep_iff_lifted ad cantor fq).mp rm
  obtain ⟨n,ln,pn⟩ := h.restrictLaw lm by'
  obtain ⟨B,ib⟩ := h.inverseExists fq b
  obtain ⟨T,lT,pT⟩ := h.restrictLaw lM.1 (invSub fq ib)
  refine ⟨n,(h.rep_iff_lifted ad cantor fq).mpr ⟨ln,T,(h.liftedIff fq ln lT).mpr ?_⟩,pn⟩
  intro a A ay ia
  rw [pT _ (invSub fq ia),pn _ ay]
  apply (h.liftedIff fq lm lM.1).mp lM _ _ ((h.meetLeft _ _).trans ay)
  intro x
  rw [h.meetDef,ia,ib]
  constructor
  · rintro ⟨⟨y,xy,ya⟩,t,xt,tb⟩
    exact ⟨y,xy,(h.meetDef _ _ _).mpr ⟨ya,fq.unique xt xy (fq.typed xy).1 ▸ tb⟩⟩
  · rintro ⟨y,xy,u⟩
    exact ⟨⟨y,xy,h.meetLeft _ _ _ u⟩,y,xy,h.meetRight _ _ _ u⟩

theorem massUnionLe (lm : law z w (allY X) m) (ax : sub a X) (bx : sub b X)
    (un : ∀ t, e t c ↔ e t a ∨ e t b) : mass h m c ≤ mass h m a + mass h m b := by
  rw [← h.massMod lm ax bx un (h.meetDef a b)]
  exact le_add_of_nonneg_right (Mass.nn _)

theorem zeroUnion (lm : law z w (allY X) m) (ff : fn f (N w) (allY X))
    (un : unionSeq w f a) (ax : sub a X) (zero : ∀ i b, G f i b → mass h m b = 0) :
    mass h m a = 0 := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨g,fg,pg⟩ := h.prefixes (h.fullField X) lm.1 lm.2.1 ff
  have ug : unionSeq w g a := by
    intro t
    rw [un]
    constructor
    · rintro ⟨i,b,ni,ib,tb⟩
      obtain ⟨j,nj,sj⟩ := h.next ni
      obtain ⟨d,jd⟩ := fg.val nj
      exact ⟨j,d,nj,jd,(((pg _ _).mp jd).2 t).mpr ⟨i,b,(sj _).mpr (.inr rfl),ib,tb⟩⟩
    · rintro ⟨i,b,ni,ib,tb⟩
      obtain ⟨k,c,ki,kc,tc⟩ := (((pg _ _).mp ib).2 t).mp tb
      exact ⟨k,c,h.natSub ni _ ki,kc,tc⟩
  have gr : growing g := by
    intro i j b c ij ib jc t tb
    obtain ⟨k,d,ki,kd,td⟩ := (((pg _ _).mp ib).2 t).mp tb
    exact (((pg _ _).mp jc).2 t).mpr
      ⟨k,d,h.transNat (fg.typed jc).1 i ij k ki,kd,td⟩
  have all := h.induct (fun i => ∃ b, G g i b ∧ G m b z) (by fm)
    ⟨z,(pg _ _).mpr ⟨h.zero,h.prefixZero _⟩,lm.2.1⟩ (by
      rintro i j ni ij ⟨b,ib,bz⟩
      obtain ⟨c,ic⟩ := ff.val ni
      obtain ⟨d,un'⟩ := h.union b c
      have jd := (pg _ _).mpr ⟨h.nextMem ni ij,prefixNext ff ij ((pg _ _).mp ib).2 ic un'⟩
      have le := h.massUnionLe lm (fg.typed ib).2 (ff.typed ic).2 un'
      rw [show mass h m b = 0 from Mass.ext (h.valMass lm bz),zero _ _ ic,zero_add] at le
      have t := h.atMass lm (fg.typed jd).2
      rw [le_antisymm le (Mass.nn _)] at t
      exact ⟨d,jd,t⟩)
  apply le_antisymm _ (Mass.nn _)
  apply h.limitLe lm fg ug gr ax
  intro i b ib
  obtain ⟨c,ic,cz⟩ := all i (fg.typed ib).1
  rw [fg.unique ib ic (fg.typed ib).1]
  exact (show mass h m c = 0 from Mass.ext (h.valMass lm cz)).le
end ZF
end
end IU842
