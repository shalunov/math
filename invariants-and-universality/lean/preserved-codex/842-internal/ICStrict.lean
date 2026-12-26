import ICCard
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k n f g : V} {X Y : V → Prop}

namespace ZF
variable (h : ZF z w)
include h

theorem squeeze (s : succ i j) (lt : ltSize (members j) (members j)) :
    ltSize (members i) (members i) := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨f,hf,y,yj,miss⟩ := lt
  have ij := (s i).mpr (.inr rfl)
  obtain ⟨d,id⟩ := hf.1.val ij
  have di : d ≠ y := fun eq => miss ⟨_,eq ▸ id⟩
  have pj (x : V) (xi : e x i) : e x j := (s x).mpr (.inl xi)
  have free {x : V} (xi : e x i) (xd : G f x d) : False :=
    h.irreflexive i (hf.2 _ _ _ xd id ▸ xi)
  let P := fun x v => (G f x v ∧ v ≠ i) ∨ (G f x i ∧ v = d)
  obtain ⟨g,fg,pg⟩ := h.assign i P (by fm) (members i) (by
    intro x xi
    obtain ⟨v,xv⟩ := hf.1.val (pj _ xi)
    by_cases vi : v = i
    · subst v
      refine ⟨d,.inr ⟨xv,rfl⟩,?_⟩
      rintro u (⟨xu,ne⟩|⟨_,eq⟩)
      · exact (ne (hf.1.unique xu xv (pj _ xi))).elim
      · exact eq
    · refine ⟨v,.inl ⟨xv,vi⟩,?_⟩
      rintro u (⟨xu,_⟩|⟨xi',_⟩)
      · exact hf.1.unique xu xv (pj _ xi)
      · exact (vi (hf.1.unique xv xi' (pj _ xi))).elim) (by
    rintro x v xi (⟨xv,ne⟩|⟨xi',rfl⟩)
    · exact ((s _).mp (hf.1.typed xv).2).resolve_right ne
    · exact ((s _).mp (hf.1.typed id).2).resolve_right fun eq => free xi (eq.symm ▸ xi'))
  refine ⟨g,⟨fg,?_⟩,?_⟩
  · intro x t v xv tv
    obtain ⟨xi,xp⟩ := (pg _ _).mp xv
    obtain ⟨ti,tp⟩ := (pg _ _).mp tv
    rcases xp with ⟨a,_⟩|⟨a,rfl⟩ <;> rcases tp with ⟨b,_⟩|⟨b,eq⟩
    · exact hf.2 _ _ _ a b
    · exact (free xi (eq ▸ a)).elim
    · exact (free ti b).elim
    · exact hf.2 _ _ _ a b
  · rcases (s _).mp yj with yi|rfl
    · refine ⟨y,yi,?_⟩
      rintro ⟨x,xy⟩
      rcases ((pg _ _).mp xy).2 with ⟨xy',_⟩ | ⟨_,eq⟩
      · exact miss ⟨_,xy'⟩
      · exact di eq.symm
    · refine ⟨d,((s _).mp (hf.1.typed id).2).resolve_right di,?_⟩
      rintro ⟨x,xd⟩
      obtain ⟨xi,xp⟩ := (pg _ _).mp xd
      rcases xp with ⟨xd',_⟩|⟨xy,_⟩
      · exact free xi xd'
      · exact miss ⟨_,xy⟩

theorem pigeonhole (ni : N w i) : ¬ltSize (members i) (members i) := by
  have : Nonempty V := ⟨z⟩
  exact h.induct (fun n => ¬ltSize (members n) (members n)) (by fm)
    (fun ⟨_,_,_,az,_⟩ => h.empty _ az) (fun _ _ _ s ih lt => ih (h.squeeze s lt)) i ni

theorem smallerNat (ni : N w i) (nj : N w j) :
    ltSize (members i) (members j) ↔ e i j := by
  constructor
  · intro lt
    rcases h.tri ni nj with ij|rfl|ji
    · exact ij
    · exact (h.pigeonhole ni lt).elim
    · obtain ⟨f,hf,_⟩ := lt
      obtain ⟨g,hg,pg⟩ := h.idGraph (.ofSet j) (Y := members i) (h.transNat ni j ji)
      obtain ⟨t,ht,pt⟩ := h.composeInj (.ofSet i) hf hg
      exfalso
      refine h.pigeonhole ni ⟨t,ht,j,ji,?_⟩
      rintro ⟨_,aj⟩
      obtain ⟨b,_,bj⟩ := (pt _ _).mp aj
      obtain ⟨bj',eq⟩ := (pg _ _).mp bj
      exact h.irreflexive j (eq ▸ bj')
  · intro ij
    obtain ⟨f,hf,pf⟩ := h.idGraph (.ofSet i) (Y := members j) (h.transNat nj i ij)
    refine ⟨f,hf,i,ij,?_⟩
    rintro ⟨a,ai⟩
    obtain ⟨ai',eq⟩ := (pf _ _).mp ai
    exact h.irreflexive i (eq ▸ ai')

theorem sizeOrder (nx : named X) (_ny : named Y) (sx : size w X i) (sy : size w Y j) :
    ltSize X Y ↔ e i j := by
  rw [← h.smallerNat sx.1 sy.1]
  constructor
  · intro lt
    exact h.strictLeft (.ofSet i) (h.equipSymm (.ofSet i) sx.2) (h.strictRight nx lt sy.2)
  · intro lt
    exact h.strictLeft nx sx.2 (h.strictRight (.ofSet i) lt (h.equipSymm (.ofSet j) sy.2))

theorem sizeUnique (nx : named X) (sx : size w X i) (sy : size w X j) : i = j := by
  have no : ¬ltSize X X := fun lt => h.irreflexive i ((h.sizeOrder nx nx sx sx).mp lt)
  rcases h.tri sx.1 sy.1 with ij|ij|ji
  · exact (no ((h.sizeOrder nx nx sx sy).mpr ij)).elim
  · exact ij
  · exact (no ((h.sizeOrder nx nx sy sx).mpr ji)).elim
end ZF
end IU842
