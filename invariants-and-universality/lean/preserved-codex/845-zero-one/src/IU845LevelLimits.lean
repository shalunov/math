import IU845WeightedSum
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}
variable {i j k l m n f g p q u v t r s A B C D' H F R J K X T U Y : V}
noncomputable section
set_option maxRecDepth 7500
set_option maxHeartbeats 5000000


def climbs845 (h : ZF z w) (C f F : V) :=
  fn f (N w) (unit845 h C) ∧
  (∀ i j a b, e i j → G f i a → G f j b → ∀ x, e x C → mass h a x ≤ mass h b x) ∧
  (∀ i a, G f i a → ∀ x, e x C → mass h a x ≤ mass h F x) ∧
  ∀ x, e x C → ∀ r : Mass h, (∀ i a, G f i a → mass h a x ≤ r) → mass h F x ≤ r

namespace ZF
variable (h : ZF z w)
include h

theorem level845 (lm : law z w (allY C) m) (ff : climbs845 h C f F)
    (ac : sub A C) (t : Mass h) (bd : ∀ x, e x A → t ≤ mass h F x) (r : Mass h)
    (ub : ∀ i a, G f i a → ∀ b, sub b A → ∀ v : Mass h, (∀ x, e x b → v ≤ mass h a x) →
      mass h m b * v ≤ r) : mass h m A * t ≤ r := by
  have : Nonempty V := ⟨z⟩
  apply h.compareCuts (mass h m A * t).ok r.ok
  intro p e'
  obtain ⟨u,v,ua,vt,lt⟩ := (Mass.readProd _ _ _).mp e'
  obtain ⟨d,dt,vd⟩ := h.upQ t.ok vt
  let s := Mass.real d
  obtain ⟨g,fg,pg⟩ := h.assign w
    (fun i b => ∃ a, G f i a ∧ ∀ x, e x b ↔ e x A ∧ ∀ y, G a x y → sub s.val y)
    (by fm) (allY C) (by
      intro i ni
      obtain ⟨a,ia⟩ := ff.1.val ni
      obtain ⟨b,pb⟩ := h.sep A (fun x => ∀ y, G a x y → sub s.val y) (by fm)
      refine ⟨b,⟨a,ia,pb⟩,?_⟩
      rintro c ⟨a',ia',pc⟩
      rw [ff.1.unique ia' ia ni] at pc
      exact h.ext fun x => (pc x).trans (pb x).symm)
    (fun _ _ _ ⟨_,_,pb⟩ x xb => ac _ ((pb x).mp xb).1)
  have lev {i a b x : V} (ia : G f i a) (ib : G g i b) :
      e x b ↔ e x A ∧ s ≤ mass h a x := by
    obtain ⟨a',ia',pb⟩ := ((pg i b).mp ib).2
    rw [ff.1.unique ia' ia (ff.1.typed ia).1] at pb
    have fa := (ff.1.typed ia).2.1
    rw [pb]
    constructor
    · exact fun ⟨xa,l⟩ => ⟨xa,l _ (h.point845 fa (ac x xa))⟩
    rintro ⟨xa,l⟩
    refine ⟨xa,?_⟩
    intro y xy
    rw [fa.unique xy (h.point845 fa (ac x xa)) (ac x xa)]
    exact l
  have un : unionSeq w g A := by
    intro x
    constructor
    · intro xa
      have ex : ∃ i a, G f i a ∧ s ≤ mass h a x := by
        by_contra no
        exact ((Mass.read_lt _ _).mp dt).not_ge ((bd _ xa).trans
          (ff.2.2.2 x (ac x xa) s fun i a ia => le_of_not_ge fun l => no ⟨i,a,ia,l⟩))
      obtain ⟨i,a,ia,sx⟩ := ex
      have ni := (ff.1.typed ia).1
      obtain ⟨b,ib⟩ := fg.val ni
      exact ⟨i,b,ni,ib,(lev ia ib).mpr ⟨xa,sx⟩⟩
    rintro ⟨i,b,ni,ib,xb⟩
    obtain ⟨a,ia⟩ := ff.1.val ni
    exact ((lev ia ib).mp xb).1
  have gr : growing g := by
    intro i j b c ij ib jc x xb
    obtain ⟨a,ia⟩ := ff.1.val (fg.typed ib).1
    obtain ⟨a',ja'⟩ := ff.1.val (fg.typed jc).1
    obtain ⟨xa,sx⟩ := (lev ia ib).mp xb
    exact (lev ja' jc).mpr ⟨xa,sx.trans (ff.2.1 _ _ _ _ ij ia ja' x (ac _ xa))⟩
  obtain ⟨n,ln,pn⟩ := h.scale845 lm s
  have le : mass h n A ≤ r := by
    apply h.limitLe ln fg un gr ac
    intro i b ib
    obtain ⟨a,ia⟩ := ff.1.val (fg.typed ib).1
    rw [pn b (fg.typed ib).2]
    exact ub _ _ ia b (fun _ xb => ((lev ia ib).mp xb).1) s fun _ xb => ((lev ia ib).mp xb).2
  rw [pn A ac] at le
  exact G.liftSub le ((Mass.readProd _ _ _).mpr ⟨u,v,ua,(Mass.rational v d).mpr vd,lt⟩)

end ZF
end
end IU842
