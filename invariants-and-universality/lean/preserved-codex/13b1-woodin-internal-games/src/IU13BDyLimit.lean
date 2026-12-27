import IU13BDyNesting

/-! A supremum and infimum for the two endpoint sets in the given line. -/
namespace IU13B.ModelBT.Line.Dyad
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU13B.ModelBT.Line.Intervals IU13B.ModelBT.Wadge
universe u
variable {M : ZFCModel.{u}} {L : Line M} {a b c d p q x y i j k F J R u v I t r T B D f g : M.obj}

theorem infimum {C : M.obj} (l : L.Valid) (s : M.sub C L.X)
    (n : ∃ a, M.mem a C) (u : ∃ a, M.mem a L.X ∧ ∀ z, M.mem z C → L.le a z) :
    ∃ y, M.mem y L.X ∧ (∀ a, M.mem a C → L.le y a) ∧
      ∀ a, M.mem a L.X → (∀ z, M.mem z C → L.le a z) → L.le a y := by
  obtain ⟨D,e⟩ := M.cut L.X (push C (M.env L.order))
    (fun t => ∀ z, M.mem z (t 1) → t 0 = z ∨ M.atPair (t 2) (t 0) z) (by int16410)
  change ∀ a, M.mem a D ↔ M.mem a L.X ∧ ∀ z, M.mem z C → L.le a z at e
  obtain ⟨a,ha⟩ := n
  obtain ⟨m,w,r'⟩ := u
  obtain ⟨y,hy,h,b'⟩ := l.complete _ (fun _ d => ((e _).mp d).1)
    ⟨_,(e _).mpr ⟨w,r'⟩⟩ ⟨a,s _ ha,fun _ d => ((e _).mp d).2 _ ha⟩
  exact ⟨y,hy,fun z hz => b' _ (s _ hz) (fun _ d => ((e _).mp d).2 _ hz),
    fun _ d k => h _ ((e _).mpr ⟨d,k⟩)⟩

def Tight (L : Line M) (u p q : M.obj) :=
  M.mem p L.X ∧ M.mem q L.X ∧ L.le p q ∧
  (∀ i a b, PairAt M u i a b → L.le a p ∧ L.le q b) ∧
  (∀ a, L.lt a p → ∃ i x y, PairAt M u i x y ∧ L.lt a x) ∧
  (∀ b, L.lt q b → ∃ i x y, PairAt M u i x y ∧ L.lt y b)

theorem limits (s : Setup L J F) (w : Path L J F x u) : ∃ p q, Tight L u p q := by
  have l := s.valid
  obtain ⟨A,d⟩ := M.cut L.X (M.env u) (fun t => ∃ i b, PairAt M (t 1) i (t 0) b)
    (by apply D.some; apply D.some; apply def_pairAt)
  obtain ⟨C,e⟩ := M.cut L.X (M.env u) (fun t => ∃ i a, PairAt M (t 1) i a (t 0))
    (by apply D.some; apply D.some; apply def_pairAt)
  change ∀ y, M.mem y A ↔ M.mem y L.X ∧ ∃ i b, PairAt M u i y b at d
  change ∀ y, M.mem y C ↔ M.mem y L.X ∧ ∃ i a, PairAt M u i a y at e
  have st := w.2.1
  have ord (a b) (ha : M.mem a A) (hb : M.mem b C) : L.le a b := by
    obtain ⟨_,_,_,p⟩ := (d _).mp ha
    obtain ⟨_,_,_,q⟩ := (e _).mp hb
    exact .inr (cross s w p q)
  have ha := (d _).mpr ⟨l.zero,_,_,st⟩
  have hc := (e _).mpr ⟨l.one,_,_,st⟩
  obtain ⟨p,mp,bp,kp⟩ := l.complete A (fun _ m => ((d _).mp m).1)
    ⟨_,ha⟩ ⟨_,l.one,fun _ ma => ord _ _ ma hc⟩
  obtain ⟨q,mq,bq,kq⟩ := infimum l (fun _ m => ((e _).mp m).1)
    ⟨_,hc⟩ ⟨_,l.zero,fun _ t => ord _ _ ha t⟩
  refine ⟨p,q,mp,mq,kq _ mp (fun _ h => kp _ ((e _).mp h).1 (fun _ m => ord _ _ m h)),?_,?_,?_⟩
  · intro i a b h
    obtain ⟨a',b'⟩ := less l (info s w h).2
    exact ⟨bp _ ((d _).mpr ⟨a',_,_,h⟩),bq _ ((e _).mpr ⟨b',_,_,h⟩)⟩
  · intro a h
    apply Classical.byContradiction
    intro no
    apply not_back l h
    apply kp _ (less l h).1
    intro y hy
    obtain ⟨m,i,b,z⟩ := (d _).mp hy
    exact to_left l m (less l h).1 (fun u' => no ⟨i,y,b,z,u'⟩)
  · intro b h
    apply Classical.byContradiction
    intro no
    apply not_back l h
    apply kq _ (less l h).2
    intro y hy
    obtain ⟨m,i,a,z⟩ := (e _).mp hy
    exact to_left l (less l h).2 m (fun u' => no ⟨i,a,y,z,u'⟩)

theorem reflected (l : L.Valid) (m : M.mem p L.X) (n : M.mem q L.X) :
    ∃ a, M.mem a L.X ∧ L.add a q = L.add p p := by
  obtain ⟨x,hx,e⟩ := l.neg _ n
  have t' := add_in l m m
  refine ⟨_,add_in l t' hx,?_⟩
  rw [l.add_assoc _ _ _ t' hx n,l.add_comm _ _ hx n,e,l.add_zero _ t']

theorem no_gap (s : Setup L J F) (w : Path L J F x u) (h : Tight L u p q) : p = q := by
  have l := s.valid
  obtain ⟨mp,mq,e,k,low,high⟩ := h
  rcases e with e|e
  · exact e
  obtain ⟨a,ha,aa⟩ := reflected l mp mq
  obtain ⟨b,hb,bb⟩ := reflected l mq mp
  have ap : L.lt a p := by
    apply unshift l ha mp mq
    rw [aa,l.add_comm _ _ mp mq]
    exact add_shift l e mp
  have qb : L.lt q b := by
    apply unshift l mq hb mp
    rw [bb,l.add_comm _ _ mq mp]
    exact add_shift l e mq
  obtain ⟨_,_,_,m,am⟩ := low _ ap
  obtain ⟨_,_,_,n,nb⟩ := high _ qb
  obtain ⟨i,y,z,r',yy,zz⟩ := together s w m n
  obtain ⟨yp,qz⟩ := k i _ _ r'
  obtain ⟨c,⟨cy,_,eq⟩,_,t'⟩ := step s w r'
  have mc := (less l cy).2
  have dbl (c p) (_mc : M.mem c L.X) (cp : L.le c p) : L.le (L.add c c) (L.add p p) := by
    rcases cp with rfl|cp
    · exact .inl rfl
    · exact .inr (add_both l cp cp)
  rcases t' with ⟨_,g'⟩|⟨_,g'⟩
  · have j' := add_bound l (strict_weak l am yy) qz mq
    rw [aa,← eq] at j'
    exact (not_back l j' (dbl _ _ mc (k _ _ _ g').1)).elim
  · have j' := add_bound l (weak_strict l zz nb) yp (less l cy).1
    rw [bb,l.add_comm _ _ (less l (info s w r').2).2 (less l cy).1,← eq] at j'
    exact (not_back l j' (dbl _ _ mq (k _ _ _ g').2)).elim

end IU13B.ModelBT.Line.Dyad
