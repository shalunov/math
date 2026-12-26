import ICMaximizing
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k m n f g p q u v t s r A C X Y L K M : V}

def span (f i j b : V) := ∀ t, e t b ↔ ∃ k a, sub i k ∧ sub k j ∧ G f k a ∧ e t a
def tail (w f i b : V) := ∀ t, e t b ↔ ∃ k a, N w k ∧ sub i k ∧ G f k a ∧ e t a
def limsup (w f a : V) := ∀ t, e t a ↔ ∀ i, N w i → ∃ j b, N w j ∧ sub i j ∧ G f j b ∧ e t b

noncomputable section
namespace ZF
variable (h : ZF z w)
include h
theorem spanExists (ff : fn f (N w) (allY Y)) (i j : V) :
    ∃! b, span f i j b := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨b,hb⟩ := h.sep Y (fun t => ∃ k a, sub i k ∧ sub k j ∧ G f k a ∧ e t a) (by fm)
  have bs : span f i j b := fun t => (hb _).trans (and_iff_right_of_imp
    fun ⟨_,_,_,_,ka,ta⟩ => (ff.typed ka).2 t ta)
  exact ⟨b,bs,fun _ s => h.ext fun t => (s t).trans (bs t).symm⟩

omit h in
theorem spanSub (ff : fn f (N w) (allY Y)) (sa : span f i j a) : sub a Y := by
  intro x xa
  obtain ⟨_,_,_,_,ku,xu⟩ := (sa _).mp xa
  exact (ff.typed ku).2 _ xu

theorem spanSingleton (ff : fn f (N w) (allY Y)) (ia : G f i a) (s : span f i i b) :
    a = b := by
  symm
  apply h.ext
  intro t
  rw [s]
  refine ⟨?_,fun ta => ⟨i,a,.refl _,.refl _,ia,ta⟩⟩
  rintro ⟨k,u,ik,ki,ku,tu⟩
  have eq := h.antisymm ki ik
  subst k
  exact ff.unique ku ia (ff.typed ia).1 ▸ tu

theorem spanStep (ff : fn f (N w) (allY Y)) (ij : sub i j)
    (jk : succ j k) (sa : span f i j a) (kb : G f k b) (sc : span f i k c) :
    ∀ t, e t c ↔ e t a ∨ e t b := by
  intro t
  rw [sc,sa]
  have jk' : sub j k := fun _ e => (jk _).mpr (.inl e)
  constructor
  · rintro ⟨l,u,il,lk,lu,tu⟩
    have lj : sub l j ∨ l = k := by
      rcases h.tri (ff.typed lu).1 (ff.typed kb).1 with lt|eq|gt
      · rcases (jk _).mp lt with lt'|rfl
        · exact .inl (h.transNat (h.natSub (ff.typed kb).1 j ((jk _).mpr (.inr rfl))) l lt')
        · exact .inl (.refl _)
      · exact .inr eq
      · exact (h.irreflexive k (lk _ gt)).elim
    rcases lj with sub'|rfl
    · exact .inl ⟨l,u,il,sub',lu,tu⟩
    · exact .inr (ff.unique lu kb (ff.typed kb).1 ▸ tu)
  · rintro (⟨l,u,il,lj,lu,tu⟩|tb)
    · exact ⟨l,u,il,lj.trans jk',lu,tu⟩
    · exact ⟨k,b,ij.trans jk',.refl _,kb,tb⟩

theorem sumDeficit (lm : law z w (allY Y) m) (ln : law z w (allY Y) n)
    (S : Mass h) (ub : ∀ u, sub u Y → h.score Y m n u ≤ S)
    (ay : sub a Y) (by' : sub b Y) (un : ∀ t, e t c ↔ e t a ∨ e t b)
    {x y t : Mass h} (ha : S + y ≤ h.score Y m n a + x)
    (hb : S + t ≤ h.score Y m n b + y) : S + t ≤ h.score Y m n c + x := by
  obtain ⟨d,hd⟩ := h.sep a (fun u => e u b) (by
    have : Nonempty V := ⟨z⟩; fm)
  have dy : sub d Y := fun _ s => ay _ ((hd _).mp s).1
  have eq := h.scoreMod lm ln ay by' un hd
  apply le_of_add_le_add_right (a := S+y)
  calc
    _ = (S+y) + (S+t) := add_comm _ _
    _ ≤ (h.score Y m n a + x) + (h.score Y m n b + y) := add_le_add ha hb
    _ = (h.score Y m n c + h.score Y m n d) + (x+y) := by rw [eq]; ac_rfl
    _ ≤ (h.score Y m n c + S) + (x+y) := add_le_add (add_le_add le_rfl (ub d dy)) le_rfl
    _ = _ := by ac_rfl

set_option maxHeartbeats 800000 in
theorem testDeficit (lm : law z w (allY Y) m) (ln : law z w (allY Y) n)
    (S x : Mass h) :
    ∃ T, ∀ (j : NN h) b, sub b Y →
      (G T j.val b ↔ S+j.next.fee ≤ h.score Y m n b + x) := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨F,fF,pF⟩ := h.feeSeries
  obtain ⟨W,hW⟩ := h.pow Y
  let P := fun j b => ∃ k u v c d, succ j k ∧ G F k u ∧ scoreCode z w Y m n b v ∧
    plus z w S.val u c ∧ plus z w v x.val d ∧ sub c d
  obtain ⟨T,_,pt⟩ := h.relSet w W P (by fm)
  refine ⟨T,?_⟩
  intro j b by'
  rw [pt]
  constructor
  · rintro ⟨_,_,k,u,v,c,d,jk,ku,bv,pc,pd,cd⟩
    have eq := h.uniqueSucc jk j.step
    subst k
    rw [fF.unique ku (pF j.next) j.next.nat] at pc
    rw [(h.scoreIff lm ln by').mp bv] at pd
    rw [h.plusUnique pc (Mass.sum S j.next.fee),
      h.plusUnique pd (Mass.sum (h.score Y m n b) x)] at cd
    exact cd
  · exact fun le => ⟨j.nat,(hW _).mpr by',_,_,_,_,_,j.step,pF j.next,
      (h.scoreIff lm ln by').mpr rfl,Mass.sum _ _,Mass.sum _ _,le⟩
end ZF
end
end IU842
