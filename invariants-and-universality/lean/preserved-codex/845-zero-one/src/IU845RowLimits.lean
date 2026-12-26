import IU845Rows
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}
variable {i j k l m n f g p q u v t r s A B C D' H F R J K X T U Y : V}
noncomputable section
set_option maxRecDepth 7500
set_option maxHeartbeats 5000000


namespace ZF
variable (h : ZF z w)
include h

theorem rowSeq845 (pm : prob z w (allY C) C m)
    (ff : fn f (N w) (allY C)) (un : unionSeq w f A) (gr : growing f)
    (rf : rows845 C R m A F) :
    ∃ g, climbs845 h C g F ∧ ∀ i b, G g i b → ∃ a, G f i a ∧ rows845 C R m a b := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨g,fg,pg⟩ := h.assign w (fun i b => ∃ a, G f i a ∧ rows845 C R m a b)
    (by fm) (unit845 h C) (by
      intro i ni
      obtain ⟨a,ia⟩ := ff.val ni
      obtain ⟨b,rb,ub⟩ := h.rowsAt845 pm.1 R a
      refine ⟨b,⟨a,ia,rb⟩,?_⟩
      rintro d ⟨c,ic,rd⟩
      rw [ff.unique ic ia ni] at rd
      exact ub d rd) (fun _ _ _ ⟨_,_,rb⟩ => h.rowsUnit845 pm rb)
  have link {i b : V} (ib : G g i b) := ((pg i b).mp ib).2
  have mono {a b d p : V} (ad : sub a d) (rb : rows845 C R m a b)
      (rp : rows845 C R m d p) (x : V) (xc : e x C) : mass h b x ≤ mass h p x := by
    obtain ⟨u,su⟩ := h.sliceAt845 C R a x
    obtain ⟨v,sv⟩ := h.sliceAt845 C R d x
    rw [h.sliceVal845 pm.1 rb xc su,h.sliceVal845 pm.1 rp xc sv]
    apply h.massMono pm.1 _ sv.subset
    intro y yu
    obtain ⟨yc,t,et,ta⟩ := (su y).mp yu
    exact (sv y).mpr ⟨yc,t,et,ad t ta⟩
  refine ⟨g,⟨fg,?_,?_,?_⟩,fun _ _ ib => link ib⟩
  · intro i j b c ij ib jc
    obtain ⟨a,ia,rb⟩ := link ib
    obtain ⟨d,jd,rc⟩ := link jc
    exact mono (gr i j a d ij ia jd) rb rc
  · intro i b ib
    obtain ⟨a,ia,rb⟩ := link ib
    exact mono (fun x xa => (un x).mpr ⟨i,a,(ff.typed ia).1,ia,xa⟩) rb rf
  intro x xc r ub
  obtain ⟨u,su⟩ := h.sliceAt845 C R A x
  rw [h.sliceVal845 pm.1 rf xc su]
  obtain ⟨k,fk,pk⟩ := h.assign w (fun i b => ∃ a, G f i a ∧ slice845 C R a x b)
    (by fm) (allY C) (by
      intro i ni
      obtain ⟨a,ia⟩ := ff.val ni
      obtain ⟨b,sb⟩ := h.sliceAt845 C R a x
      refine ⟨b,⟨a,ia,sb⟩,?_⟩
      rintro c ⟨d,id',sc⟩
      rw [ff.unique id' ia ni] at sc
      exact h.sliceEq845 sc sb) (fun _ _ _ ⟨_,_,sb⟩ => sb.subset)
  apply h.limitLe pm.1 fk _ _ su.subset
  · intro i b ib
    obtain ⟨a,ia,sb⟩ := ((pk _ _).mp ib).2
    obtain ⟨d,di⟩ := fg.val (fk.typed ib).1
    obtain ⟨a',ia',rd⟩ := link di
    rw [ff.unique ia' ia (ff.typed ia).1] at rd
    rw [← h.sliceVal845 pm.1 rd xc sb]
    exact ub _ _ di
  · intro y
    rw [su]
    constructor
    · rintro ⟨yc,t,et,ta⟩
      obtain ⟨i,a,ni,ia,tm⟩ := (un _).mp ta
      obtain ⟨b,sb⟩ := h.sliceAt845 C R a x
      exact ⟨i,b,ni,(pk _ _).mpr ⟨ni,a,ia,sb⟩,(sb y).mpr ⟨yc,t,et,tm⟩⟩
    rintro ⟨i,b,ni,ib,yb⟩
    obtain ⟨a,ia,sb⟩ := ((pk _ _).mp ib).2
    obtain ⟨yc,t,et,ta⟩ := (sb y).mp yb
    exact ⟨yc,t,et,(un _).mpr ⟨i,a,ni,ia,ta⟩⟩
  intro i j b c ij ib jc y yb
  obtain ⟨a,ia,sb⟩ := ((pk _ _).mp ib).2
  obtain ⟨d,jd,sc⟩ := ((pk _ _).mp jc).2
  obtain ⟨yc,t,et,ta⟩ := (sb y).mp yb
  exact (sc _).mpr ⟨yc,t,et,gr _ _ _ _ ij ia jd t ta⟩

theorem rowSum845 (lm : law z w (allY C) m) (tr : tape845 C R)
    (ra : rows845 C R m a f) (rb : rows845 C R m b g) (rc : rows845 C R m c F)
    (dj : ∀ t, e t a → ¬e t b) (un : ∀ t, e t c ↔ e t a ∨ e t b)
    (x : V) (xc : e x C) : mass h f x + mass h g x = mass h F x := by
  obtain ⟨p,sp⟩ := h.sliceAt845 C R a x
  obtain ⟨q,sq⟩ := h.sliceAt845 C R b x
  obtain ⟨r,sr⟩ := h.sliceAt845 C R c x
  rw [h.sliceVal845 lm ra xc sp,h.sliceVal845 lm rb xc sq,h.sliceVal845 lm rc xc sr]
  apply h.massSplit lm sp.subset sq.subset sr.subset
  · intro y yp yq
    obtain ⟨_,t,et,ta⟩ := (sp _).mp yp
    obtain ⟨_,s,es,sb⟩ := (sq _).mp yq
    exact dj _ ta (h.evOne845 tr es et ▸ sb)
  intro y
  rw [sp,sq,sr]
  constructor
  · rintro ⟨yc,t,et,tc⟩
    exact ((un t).mp tc).elim (fun ta => .inl ⟨yc,t,et,ta⟩) (fun tb => .inr ⟨yc,t,et,tb⟩)
  rintro (⟨yc,t,et,ta⟩|⟨yc,t,et,tb⟩)
  · exact ⟨yc,t,et,(un t).mpr (.inl ta)⟩
  exact ⟨yc,t,et,(un t).mpr (.inr tb)⟩

end ZF
end
end IU842
