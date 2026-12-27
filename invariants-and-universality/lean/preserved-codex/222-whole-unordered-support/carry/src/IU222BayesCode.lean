import IU222BayesTests
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P : Real M → Prop} {X Y W : Real M → Real M}
  {I T : N M → Real M → Prop} {i j w v a b c d e f : Γ → N M}

theorem branchD (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (z : SignalD M W) (u : ChoiceDef M I) (l : Num A i) (m : Num A w) (n : Num A v) :
    D A (fun t => Branch P X Y W I (i t) (w t) (v t)) := by
  let r := RV.view (V.last A)
  let s := RV.view (V.last A.up)
  let g := histD p x m.up r
  let k := u l.up r
  let q := histD p x m.up.up s
  let t := u l.up.up s
  let b := real_eq_d (z r.up) (z s)
  let a := real_eq_d (y r.up) (y s)
  exact (allR (g.imp (k.imp (histD p x n.up r)))).and
    ((allR (allR (g.up.imp (k.up.imp ((histD p x n.up.up s).imp
      (b.imp (q.and (t.and a)))))))).and
     (allR (allR (g.up.imp (k.up.imp (q.imp (t.imp (a.imp b))))))))

def BayesConflict (P : Real M → Prop) (X Y W : Real M → Real M) (I T : N M → Real M → Prop)
    (i j w v a b c d e f : N M) (r : Real M) :=
  Branch P X Y W I i w v ∧
  ((weighted (weighted b d) e < weighted (weighted a c) f ∧
      ProductHigh P X Y W I T i j w v a b c d e f r) ∨
   (weighted (weighted a c) f < weighted (weighted b d) e ∧
      ProductLow P X Y W I T i j w v a b c d e f r))

theorem bayesConflictD (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (z : SignalD M W) (u : ChoiceDef M I) (t : ChoiceDef M T)
    (l : Num A i) (k : Num A j) (m : Num A w) (n : Num A v)
    (a' : Num A a) (b' : Num A b) (c' : Num A c) (d' : Num A d)
    (e' : Num A e) (f' : Num A f) {r : Γ → Real M} (s : RV A r) :
    D A (fun h => BayesConflict P X Y W I T (i h) (j h) (w h) (v h)
      (a h) (b h) (c h) (d h) (e h) (f h) (r h)) := by
  let h := histD p x m s
  let g := u l s
  let α := aboveD p x y u l m a' b' (y s)
  let β := aboveD p x z t k n c' d' (z s)
  let δ := aboveD p x y (bothTestsD u t) (l.cp k) m e' f' (y s)
  let q := weightedD (weightedD b' d') e'
  let o := weightedD (weightedD a' c') f'
  exact (branchD p x y z u l m n).and
    (((q.lt o).and (h.and (g.and (α.and (β.and δ.neg))))).or
     ((o.lt q).and (h.and (g.and (α.neg.and (β.neg.and δ))))))

def Violation (P : Real M → Prop) (X Y W : Real M → Real M) (I T : N M → Real M → Prop)
    (k : N M) :=
  let l := lo (lo k)
  let m := hi (lo k)
  let n := lo (hi k)
  let q := lo (hi (hi k))
  let t := hi (hi (hi k))
  BayesConflict P X Y W I T (lo l) (hi l) (lo m) (hi m)
    (lo n) (hi n) (lo q) (hi q) (lo t) (hi t)

theorem violationD (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (z : SignalD M W) (u : ChoiceDef M I) (t : ChoiceDef M T) :
    ChoiceDef M (Violation P X Y W I T) :=
  fun k r => bayesConflictD p x y z u t k.lo.lo.lo k.lo.lo.hi k.lo.hi.lo k.lo.hi.hi
    k.hi.lo.lo k.hi.lo.hi k.hi.hi.lo.lo k.hi.hi.lo.hi k.hi.hi.hi.lo k.hi.hi.hi.hi r

end IU222FO.Decode
