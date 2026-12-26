import IU841SquareChart
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y r : M}


open IU842 (allY)
variable {f g s X L m a : M}

open Data (layer)
variable {h : d.Inputs K} {n : NatI h.zf} {u v : NatI h.zf → Money h.zf}

open IU842 (mass)
variable {T A B : M}
variable {P p t U V W J R : M}
variable {F : M}
open IU842 (cyl)
variable {l r' w D : M}


theorem prefixEquiv {i j : NatI h.zf} (c : Paired h.zf P p t)
    (ij : ∀ k : NatI h.zf, (k+k < n ↔ k < i) ∧ ((k+k).next < n ↔ k < j))
    {a b u v : M}
    (xa : ap p x a) (xb : ap t x b) (wu : ap p w u) (wv : ap t w v) :
    IU842.agrees n.val x w ↔ IU842.agrees i.val a u ∧ IU842.agrees j.val b v := by
  have ev (k : NatI h.zf) := c.evenBit _ _ xa k
  have od (k : NatI h.zf) := c.oddBit _ _ xb k
  constructor
  · intro e
    constructor
    · intro m mi
      let k : NatI h.zf := ⟨m,natSub h.zf i.nat _ mi⟩
      exact (ev k).trans ((e _ ((ij k).1.mpr mi)).trans (c.evenBit _ _ wu k).symm)
    · intro m mj
      let k : NatI h.zf := ⟨m,natSub h.zf j.nat _ mj⟩
      exact (od k).trans ((e _ ((ij k).2.mpr mj)).trans (c.oddBit _ _ wv k).symm)
  · rintro ⟨ea,eb⟩ m mn
    obtain ⟨q,o,add,e⟩ := position h.zf (natSub h.zf n.nat _ mn)
    let k : NatI h.zf := ⟨q,add.1⟩
    rw [addUnique h.zf add (addVal h.zf k k)] at e
    rcases e with rfl|e
    · exact (ev k).symm.trans ((ea _ ((ij k).1.mp mn)).trans (c.evenBit _ _ wu k))
    · rw [h.zf.unique e (k+k).step] at mn ⊢
      exact (od k).symm.trans ((eb _ ((ij k).2.mp mn)).trans (c.oddBit _ _ wv k))

theorem cylinderSplit (c : SquareChart h P f g p t l r') (n : NatI h.zf)
    (cu : cyl P n.val x U) :
    ∃ i : NatI h.zf, ∃ a D A B, cyl P i.val a D ∧ IU842.inverseImage f D A ∧
      sub A d.C ∧ sub B d.C ∧ Rectangle l r' U A B := by
  have z := zf842 h.zf
  obtain ⟨x',xn,xx⟩ := z.trace x n.val
  have xp := (c.chart.space _).mpr (xn.trans (z.natSub n.nat))
  obtain ⟨a,⟨_,xa⟩,_⟩ := c.pair.left.2 _ xp
  obtain ⟨b,⟨_,xb⟩,_⟩ := c.pair.right.2 _ xp
  obtain ⟨i,j,ij⟩ := pairedIndices h.zf n
  obtain ⟨D,cd⟩ := z.cylExists P i.val a
  obtain ⟨V,cv⟩ := z.cylExists P j.val b
  obtain ⟨A,da⟩ := z.inverseExists (fn842.mpr c.chart.toSubset) D
  obtain ⟨B,vb⟩ := z.inverseExists (fn842.mpr c.chart.toSubset) V
  have ac := invInside c.chart.toSubset da
  have bc := invInside c.chart.toSubset vb
  refine ⟨i,a,D,A,B,cd,da,ac,bc,?_⟩
  have test (w y s : M) (wy : ap l w y) (ws : ap r' w s) :
      E w U ↔ E y A ∧ E s B := by
    obtain ⟨u,⟨up,yu⟩,_⟩ := c.chart.toSubset.2 _ (apTyped c.coords.fst.1 wy).2
    obtain ⟨v,⟨vp,sv⟩,_⟩ := c.chart.toSubset.2 _ (apTyped c.coords.snd.1 ws).2
    have e : IU842.agrees n.val x w ↔ IU842.agrees n.val x' w :=
      ⟨fun q m mn => (xx m mn).trans (q m mn),fun q m mn => (xx m mn).symm.trans (q m mn)⟩
    have yA : E y A ↔ IU842.agrees i.val a u := (invMem c.chart.toSubset da yu).trans
      ((cd _).trans (and_iff_right up))
    have sB : E s B ↔ IU842.agrees j.val b v := (invMem c.chart.toSubset vb sv).trans
      ((cv _).trans (and_iff_right vp))
    exact (cu _).trans ((and_iff_right (apTyped c.coords.fst.1 wy).1).trans
      (e.trans ((prefixEquiv (h := h) c.pair ij xa xb (c.left _ _ _ wy yu)
        (c.right _ _ _ ws sv)).trans (and_congr yA sB).symm)))
  intro y s
  constructor
  · rintro ⟨w,wu,wy,ws⟩
    exact (test _ _ _ wy ws).mp wu
  · rintro ⟨ya,sb⟩
    obtain ⟨w,_,wy,ws⟩ := c.glue (ac _ ya) (bc _ sb)
    exact ⟨w,(test _ _ _ wy ws).mpr ⟨ya,sb⟩,wy,ws⟩
end
end IU841.Link
