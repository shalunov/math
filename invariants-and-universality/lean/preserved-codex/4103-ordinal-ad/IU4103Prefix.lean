import IU4103Graphs
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]

/-- The relation whose underlying ordered pairs are to form one row of K. -/
def cell (D P v p : V) := ∃ x y : V, x ∈ D ∧ y ∈ D ∧ pair p x y ∧ meet P v x y
def cutRow (D P v b : V) := ∀ p : V, p ∈ b ↔ cell D P v p

def cellF (D P v p : Nat) : F :=
  ex (ex (both (.mem 1 (D+2)) (both (.mem 0 (D+2))
    (both (pairF (p+2) 1 0) (meetF (P+2) (v+2) 1 0)))))
def cutRowF (D P v b : Nat) : F :=
  .all (iffF (.mem 0 (b+1)) (cellF (D+1) (P+1) (v+1) 0))
theorem cellS (s : Nat → V) (D P v p : Nat) :
    sat (cellF D P v p) s ↔ cell (s D) (s P) (s v) (s p) := by
  simp only [cellF,cell,exS,andS,sat,pairS,meetS,push]
theorem cutRowS (s : Nat → V) (D P v b : Nat) :
    sat (cutRowF D P v b) s ↔ cutRow (s D) (s P) (s v) (s b) := by
  simp only [cutRowF,cutRow,iffS,cellS,sat,push]

theorem cutRowExists (H : ZF V) (D P v : V) : ∃ b : V, cutRow D P v b := by
  obtain ⟨u,hu⟩ := H.2.2.2.2.2.1 D
  obtain ⟨t,ht⟩ := H.2.2.2.2.2.1 u
  obtain ⟨b,hb⟩ := sep H t (cell D P v) (cellF 1 2 3 0)
    (push D (push P (fun _ => v))) (by intro; simp only [cellS,push])
  refine ⟨b,fun p => (hb p).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨x,y,hx,hy,⟨a,c,ha,hc,hp⟩,_⟩
  apply (ht p).mpr
  intro z hz
  apply (hu z).mpr
  intro r hr
  rcases (hp z).mp hz with e|e
  · subst z
    rcases (ha r).mp hr with e|e <;> exact e.symm ▸ hx
  · subst z
    rcases (hc r).mp hr with e|e
    · exact e.symm ▸ hx
    · exact e.symm ▸ hy

theorem prefixFamily (H : ZF V) {D P a θ j : V}
    (g : graph j (el θ) (fun v => le v a)) :
    ∃ K, fam K (el θ) ∧
      (∀ i b, val K i b ↔ i ∈ θ ∧ ∃ v, val j i v ∧ cutRow D P v b) ∧
      ∀ i v x y, val j i v →
        (rel K i x y ↔ x ∈ D ∧ y ∈ D ∧ meet P v x y) := by
  obtain ⟨K,hK,eK⟩ := makeGraph (A := el θ) (B := fun _ => True) H ⟨θ,fun _ => Iff.rfl⟩
    (fun i b => ∃ v, val j i v ∧ cutRow D P v b)
    (ex (both (pairF 1 2 0) (ex (both (valF 4 3 0) (cutRowF 5 6 0 1)))))
    (push j (push D (fun _ => P)))
    (by intros; simp only [exS,andS,pairS,valS,cutRowS,push])
    (fun _ _ _ _ => trivial) (by
      intro i hi
      obtain ⟨v,hv⟩ := total g hi
      obtain ⟨c,hc⟩ := cutRowExists H D P v
      refine ⟨c,fun b => ⟨fun ⟨u,hu,hb⟩ => ?_,fun e => ⟨v,hv,e.symm ▸ hc⟩⟩⟩
      have e := unique g hu hv
      subst u
      exact ext H fun p => (hb p).trans (hc p).symm)
  refine ⟨K,hK,eK,?_⟩
  intro i v x y hv
  constructor
  · rintro ⟨b,hb,p,hp,hxy⟩
    obtain ⟨_,u,hu,k⟩ := (eK i b).mp hb
    have e := unique g hu hv
    subst u
    obtain ⟨z,t,hz,ht,kp,m⟩ := (k p).mp hp
    obtain ⟨rfl,rfl⟩ := pairInj hxy kp
    exact ⟨hz,ht,m⟩
  · rintro ⟨hx,hy,m⟩
    obtain ⟨p,hp⟩ := pairExists H x y
    obtain ⟨b,hb⟩ := cutRowExists H D P v
    exact ⟨b,(eK i b).mpr ⟨(typed g hv).1,v,hv,hb⟩,p,(hb p).mpr ⟨x,y,hx,hy,hp,m⟩,hp⟩

/-- Supremum of arbitrary internal coordinates, including the empty family. -/
theorem supExists (H : ZF V) {j θ a : V} (ha : ord a)
    (hj : graph j (el θ) (fun v => le v a)) (S : V) :
    ∃ s, sup j S s ∧ sub s a := by
  let A := fun x : V => ∃ i v : V, i ∈ S ∧ val j i v ∧ x ∈ v
  obtain ⟨b,hb⟩ := sep H a A
    (ex (ex (both (.mem 1 3) (both (valF 4 1 0) (.mem 2 0)))))
    (push S (fun _ => j)) (by intro; simp only [A,exS,andS,valS,sat,push])
  refine ⟨b,fun x => (hb x).trans (and_iff_right_of_imp ?_),fun x h => ((hb x).mp h).1⟩
  rintro ⟨i,v,_,k,h⟩
  rcases (typed hj k).2 with e|e
  · exact ha.1 _ e _ h
  · exact e ▸ h

theorem joint {K j θ a D P S u : V}
    (g : graph j (el θ) (fun v => le v a))
    (k : ∀ i v x y, val j i v → (rel K i x y ↔ x ∈ D ∧ y ∈ D ∧ meet P v x y))
    (s : sub S θ) (h : sup j S u) {x y : V} (hx : x ∈ D) (hy : y ∈ D) :
    meet K S x y ↔ meet P u x y := by
  constructor
  · intro m r hr
    obtain ⟨i,v,hi,e,rv⟩ := (h r).mp hr
    exact ((k i v x y e).mp (m i hi)).2.2 r rv
  · intro m i hi
    obtain ⟨v,hv⟩ := total g (s _ hi)
    exact (k i v x y hv).mpr ⟨hx,hy,fun r hr => m r ((h r).mpr ⟨i,v,hi,hv,hr⟩)⟩

end IU4103
