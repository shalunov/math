import IU4101RawQuotients
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101.Charts
open IU4102 IU4102.Native IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

/-- Two lower interval obligations, on the raw class sets themselves.
The second asks only for one class at each cut. -/
def PrefixLower (X R Q a : V) := ∀ j, le j a → emb (row Q j) (Quot X R j)
def TailLower (X R Q a : V) := ∀ j d, le j a → tail j a d →
  ∃ A, Quot X R j A ∧ emb (row Q d) (Quot A R a)
def TailUpper (X R Q a : V) := ∀ j d, le j a → tail j a d →
  ∀ A, Quot X R j A → emb (Quot A R a) (row Q d)

/-- The whole class at cut j is sent to a single value. Descent
on that one class puts the quotient of its extensions in the fiber. -/
theorem rawFiber (H : ZF V) {a X Q R p f h j A Z : V}
    (rep : Represents X R a Q p) (gf : graph f (row Q a) (el Z))
    (gh : graph h (el X) (el Z))
    (e : ∀ x z, val h x z ↔ ∃ u, val p x u ∧ val f u z)
    (k : ∀ x y, x ∈ X → y ∈ X → (kernel h x y ↔ meet R j x y))
    (cl : Quot X R j A) :
    ∃ z T, z ∈ Z ∧ (∀ y, y ∈ T ↔ row Q a y ∧ val f y z) ∧ emb (Quot A R a) (el T) := by
  obtain ⟨x,hx,c⟩ := cl
  obtain ⟨z,v⟩ := total gh hx
  obtain ⟨D,d⟩ := graphDomain H gf
  obtain ⟨T,t⟩ := fiberSet H D f z
  have cut (u : V) : u ∈ T ↔ row Q a u ∧ val f u z := (t u).trans (and_congr_left fun _ => d u)
  obtain ⟨s,gs,es⟩ := restrictGraph (C := el A) (D := el T) H rep.1 ⟨A,fun _ => Iff.rfl⟩
    (fun y hy => ((c y).mp hy).1) (by
      intro y u hy yu
      obtain ⟨hy',xy⟩ := (c y).mp hy
      obtain ⟨q,uq⟩ := total gf (typed rep.1 yu).2
      have qz := (kerEq gh v ((e y q).mpr ⟨u,yu,uq⟩)).mp ((k x y hx hy').mpr xy)
      exact (cut _).mpr ⟨(typed rep.1 yu).2,qz.symm ▸ uq⟩)
  refine ⟨z,T,(typed gh v).2,cut,descentInj H gs ?_⟩
  intro y u hy hu
  refine Iff.trans ?_ (rep.2 _ _ ((c _).mp hy).1 ((c _).mp hu).1)
  exact exists_congr fun q => and_congr ((es _ q).trans (and_iff_right hy))
    ((es _ q).trans (and_iff_right hu))

theorem lowerApplication (H : ZF V) {w a L C E Q X B R U b t Z : V}
    (hw : omega w) (ha : ord a) (D : Raw w a L C E Q X B R)
    (lo : PrefixLower X R Q a) (attain : TailLower X R Q a)
    (sim : Simultaneous w X U R a) (cut : Threshold a b t)
    (avoid : ¬ emb (row Q t) (el Z)) : Every Q a b Z := by
  intro f gf
  obtain ⟨_,top⟩ := allRep H ha D (.inr rfl)
  obtain ⟨j,p,h,ja,rep,gh,e,k⟩ := canonizedGraph H hw sim top gf
  have occ : Occupied C a := fun i ia _ => towerOccupied H hw ha D.lad D.tw _ ia
  have mono := fun {u v : V} (uv : le u v) (va : le v a) =>
    IU4101.rowMono H D.tw D.lad ha hw occ uv va
  have jt : j ∈ t := by
    rcases compareOrd H (leOrd ha cut.1) (leOrd ha ja) with tj|jt
    · exact (avoid (compose H (mono tj ja) (compose H (lo j ja) (descentInj H gh k)))).elim
    exact jt
  obtain ⟨d,td⟩ := tailExists H j ha
  obtain ⟨A,c,r⟩ := attain j d ja td
  obtain ⟨z,T,zt,m,l⟩ := rawFiber H rep gf gh e k c
  obtain ⟨z₀,_,empty⟩ := hw.1.1
  have da := tailAntitone H (fun i h' => (empty i h').elim) td (baseTail H empty a ha)
  exact ⟨z,T,zt,m,compose H (mono (cut.2.2 j jt d td) da) (compose H r l)⟩
end IU4101.Charts
