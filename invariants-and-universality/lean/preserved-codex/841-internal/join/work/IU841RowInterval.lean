import IU841ShiftBound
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

variable {t : M}

theorem integralPointGap (h : d.Inputs K) (pl : d.prob X L) (nt : d.num t)
    (ff : fn (el X) d.num f) (fg : fn (el X) d.num g)
    (point : ∀ x a b, ap f x a → ap g x b → d.within a b t)
    (vx : Value d X L f x) (vy : Value d X L g y) : d.within x y t := by
  obtain ⟨a,fa⟩ := realize h vx.1
  obtain ⟨b,fb⟩ := realize h vy.1
  obtain ⟨r,fr⟩ := realize h nt
  have mx : matchCut d x a.val := (matchIff h).mpr ⟨vx.1,a.ok,fa⟩
  have my : matchCut d y b.val := (matchIff h).mpr ⟨vy.1,b.ok,fb⟩
  have mt : matchCut d t r.val := (matchIff h).mpr ⟨nt,r.ok,fr⟩
  apply (measureGap (h := h) mx my mt).mpr
  constructor
  · apply valueLe h pl.1 vx mx
    intro n u v p s
    obtain ⟨w,q⟩ := layers h pl.1 g n
    obtain ⟨z,t'⟩ := sumsExist h.zf q.trace
    exact (approxGap pl ff fg p s q t' nt point).1.trans (approxLe q t' vy my)
  · apply valueLeLate h pl.1 fg vy my
    intro j n w z jn q t'
    obtain ⟨u,p⟩ := layers h pl.1 f n
    obtain ⟨v,s⟩ := sumsExist h.zf p.trace
    apply (approxGap pl ff fg p s q t' nt point).2.trans
    rw [highEq,← add_assoc]
    refine add_le_add (add_le_add (approxLe p s vx mx) (fr n).1) ?_
    apply Mass.realLe
    change 1 * j.next ≤ 1 * Dn h n
    rw [one_mul,one_mul]
    exact NN.nextLe (lt_of_le_of_lt jn (denomLarge h n))

theorem rowInterval (h : d.Inputs K) (hl : d.fair L) (A B : M) (la : d.finite A)
    (pb : d.prob d.Y B) (sub : below A B) (s t : M) (as' : ap A d.Y s)
    (sum : d.plus s t d.I) (G : M) (_ : d.event G) (x y : M)
    (rx : d.row L A G x) (ry : d.row L B G y) : d.within x y t := by
  obtain ⟨f,ff,ef,vx⟩ := rx
  obtain ⟨g,fg,eg,vy⟩ := ry
  refine integralPointGap h hl.1 sum.2.1 ff fg ?_ vx vy
  intro i a b ia ib
  obtain ⟨c,ec,ca⟩ := (ef _ _ (apTyped ff.1 ia).1).mp ia
  obtain ⟨e,ee,eb⟩ := (eg _ _ (apTyped fg.1 ib).1).mp ib
  obtain rfl := h.zf.unique ec ee
  exact Data.massInterval (regularity h) (finiteOps h) (addition h) la pb sub as' sum ca eb
end
end IU841.Link
