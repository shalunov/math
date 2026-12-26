import IU4101Insert
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101
open IU4102 IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

theorem limitRow (H : ZF V) {w a L C E Q i j k : V}
    (tw : tower w a L C E Q) (lad : ladder w a L) (ha : ord a)
    (ia : le i a) (li : lim i) (pj : ¬ void j)
    (slot : rel L i k j) (base : ∃ x, row C i x) :
    emb (row Q j) (row Q i) := by
  have low (t b : V) (v : rel L i t b) : b ∈ i := by
    obtain ⟨l,r,s⟩ := v
    rcases lad.2 i l r with h|h
    · exact (typed h.1 s).2
    · exact (typed h.1 s).2
  have sameSlot (b : V) (v : rel L i k b) : b = j := by
    obtain ⟨l,r,s⟩ := v
    obtain ⟨l',r',s'⟩ := slot
    have e := unique lad.1 r' r
    subst l'
    rcases lad.2 i l r with h|h <;> exact unique h.1 s s'
  have ja : le j a := .inl (subOfLe ha ia _ (low k j slot))
  obtain ⟨A,hA⟩ := base
  have ca : fam A (fun p => ∃ b, rel L i p b) ∧
      ∀ p b u, rel L i p b → val A p u → row C b u := by
    rcases ((tw.2.2.2 i ia).1 A).mp hA with h|⟨b,hb,_⟩|h
    · exact (li.1 h.1).elim
    · exact (li.2 ⟨b,hb⟩).elim
    · exact h.2
  obtain ⟨J,hJ⟩ := H.2.2.2.1 k k
  obtain ⟨r,gr,er⟩ := editsMap H ca.1 J (rowSet tw.1 ja)
  have atK (x d v : V) (h : val r x d) (l : val d k v) : v = x := by
    obtain ⟨_,_,e|e⟩ := editsVal ((er x d).mp h).2 l
    · exact e.2
    · exact (e.1 ((hJ k).mpr (.inl rfl))).elim
  have away (x d p v : V) (h : val r x d) (l : val d p v) (ne : p ≠ k) :
      val A p v := by
    obtain ⟨t,m,e|e⟩ := editsVal ((er x d).mp h).2 l
    · exact (ne (((hJ p).mp e.1).elim id id)).elim
    · exact e.2.symm ▸ m
  have gc := retype (D := row C i) gr (by
    intro x d v
    refine ((tw.2.2.2 i ia).1 d).mpr (.inr (.inr ⟨li,(typed gr v).2,?_⟩))
    intro p b t l m
    by_cases e : p = k
    · subst p
      exact (sameSlot _ l).symm ▸ (atK x d t v m).symm ▸ (typed gr v).1
    · exact ca.2 p b t l (away x d p t v m e))
  apply quotientLift H tw lad ha ja ia pj li.1 gc
  intro x y u v xu yv
  constructor
  · intro h
    refine (relSame H tw ia).mpr ⟨(typed gc xu).2,(typed gc yv).2,.inr (.inr ⟨li,?_⟩)⟩
    intro p b m n l g t
    by_cases e : p = k
    · subst p
      have bj := sameSlot _ l
      subst b
      exact (atK _ _ _ xu g).symm ▸ (atK _ _ _ yv t).symm ▸ h
    · have am := away _ _ _ _ xu g e
      have an := away _ _ _ _ yv t e
      have mn := unique ca.1 am an
      subst n
      exact (towerEquiv H tw lad ha (.inl (subOfLe ha ia _ (low p b l)))).1 m
        (ca.2 p b m l am)
  · intro h
    rcases ((relSame H tw ia).mp h).2.2 with m|⟨b,hb,_⟩|m
    · exact (li.1 m.1).elim
    · exact (li.2 ⟨b,hb⟩).elim
    · obtain ⟨p,g⟩ := total (typed gr xu).2 (show ∃ b, rel L i k b from ⟨j,slot⟩)
      obtain ⟨t,l⟩ := total (typed gr yv).2 (show ∃ b, rel L i k b from ⟨j,slot⟩)
      exact (atK _ _ _ xu g) ▸ (atK _ _ _ yv l) ▸ m.2 k j p t slot g l

def Occupied (C a : V) := ∀ i, le i a → ¬ void i → ∃ x, row C i x

theorem positiveStep (H : ZF V) {w a L C E Q j i : V}
    (tw : tower w a L C E Q) (lad : ladder w a L) (ha : ord a) (hw : omega w)
    (occ : Occupied C a) (pj : ¬ void j) (ia : le i a) (ji : le j i)
    (ih : ∀ k, k ∈ i → le j k → emb (row Q j) (row Q k)) :
    emb (row Q j) (row Q i) := by
  rcases ji with ji|ji
  · have pi : ¬ void i := fun h => h j ji
    by_cases s : ∃ k, succ k i
    · obtain ⟨k,hk⟩ := s
      have jk := (hk j).mp ji
      have pk : ¬ void k := by
        rcases jk with l|l
        · exact fun h => h j l
        · exact l ▸ pj
      exact compose H (ih k ((hk k).mpr (.inr rfl)) jk)
        (nextRow H tw lad ha hw ia hk pk (occ i ia pi))
    · have li : lim i := ⟨pi,s⟩
      obtain ⟨l,v⟩ := total lad.1 (show le i a ∧ lim i from ⟨ia,li⟩)
      rcases lad.2 i l v with id'|cof
      · exact limitRow H tw lad ha ia li pj ⟨l,v,id'.2 j ji⟩ (occ i ia pi)
      · obtain ⟨k,b,m,jb⟩ := cof.2.2 j ji
        exact compose H (ih b (typed cof.1 m).2 (.inl jb))
          (limitRow H tw lad ha ia li (fun h => h j jb) ⟨l,v,m⟩ (occ i ia pi))
  · subst j
    exact incl H (rowSet tw.2.2.1 ia) (fun _ z => z)

theorem rowMono (H : ZF V) {w a L C E Q : V}
    (tw : tower w a L C E Q) (lad : ladder w a L) (ha : ord a) (hw : omega w)
    (occ : Occupied C a) {j i : V} (ji : le j i) (ia : le i a) :
    emb (row Q j) (row Q i) := by
  by_cases zj : void j
  · have ja : le j a := ji.elim (fun e => .inl (subOfLe ha ia _ e)) (fun e => e.symm ▸ ia)
    have z := zeroRow H tw ja zj
    have hit : ∃ y, row Q i y := by
      by_cases zi : void i
      · exact ⟨i,(zeroRow H tw ia zi i).mpr rfl⟩
      obtain ⟨x,hx⟩ := occ i ia zi
      obtain ⟨p,g,_⟩ := quotientMap H tw lad ha ia zi
      obtain ⟨y,hy⟩ := total g hx
      exact ⟨y,(typed g hy).2⟩
    obtain ⟨y,hy⟩ := hit
    exact singletonEmb H (fun x => (z x).mp) ((z j).mpr rfl) hy
  let badAt := fun k : V => le j k ∧ ¬ ∃ A, val Q k A ∧ allows Q j A
  have iffAt (k : V) (ka : le k a) :
      (∃ A, val Q k A ∧ allows Q j A) ↔ emb (row Q j) (row Q k) := by
    obtain ⟨D,d⟩ := total tw.2.2.1 ka
    have e : el D = row Q k := funext fun x => propext
      ⟨fun hx => ⟨D,d,hx⟩,fun ⟨_,h,l⟩ => (unique tw.2.2.1 h d) ▸ l⟩
    constructor
    · rintro ⟨A,h,r⟩
      have u := unique tw.2.2.1 h d
      subst A
      exact e ▸ (show emb (row Q j) (el D) from r)
    · exact fun r => ⟨D,d,show emb (row Q j) (el D) from e.symm ▸ r⟩
  obtain ⟨D,hD⟩ := sep H a badAt
    (both (alt (.mem 1 0) (.eq 1 0)) (.imp
      (ex (both (valF 3 1 0) (allowsF 3 2 0))) .bot))
    (push j fun _ => Q) (by intro; simp only [badAt,le,orS,andS,exS,valS,allowsS,sat,push,Not])
  have below (k : V) (ka : k ∈ a) (jk : le j k) (n : k ∉ D) : emb (row Q j) (row Q k) :=
    (iffAt k (.inl ka)).mp (Classical.byContradiction fun h => n ((hD k).mpr ⟨ka,jk,h⟩))
  have empty : void D := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨k,hk,min'⟩ := H.2.1 D ne
    obtain ⟨ka,jk,bad⟩ := (hD k).mp hk
    exact bad ((iffAt k (.inl ka)).mpr (positiveStep H tw lad ha hw occ zj (.inl ka) jk
      (fun l lk jl => below l (ha.1 _ ka _ lk) jl (min' l lk))))
  exact positiveStep H tw lad ha hw occ zj ia ji
    (fun k ki jk => below k (subOfLe ha ia _ ki) jk (empty k))
end IU4101
