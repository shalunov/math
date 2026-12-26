import IU841Strict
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


theorem graphBinary {R : M → M → Prop} (defR : IU842.D₂ R) : Binary R := by
  obtain ⟨n,a,φ,hφ⟩ := defR.code
  apply binaryOf (P := {xy | R xy.1 xy.2})
  change Form.P (fun v : Fin 2 → M => R (v 0) (v 1))
  have eq : (fun v : Fin 2 → M => R (v 0) (v 1)) =
      fun v => φ.Realize (Fin.cons (v 0) (Fin.cons (v 1) a)) :=
    funext fun _ => propext (hφ _ _)
  rw [eq]
  exact scheme φ a _ _

theorem equalSections (h : d.Inputs K) (hl : d.fair L)
    (ff : fn (el d.C) d.num f) (fg : fn (el d.C) d.num g)
    (vx : Value d d.C L f x) (vy : Value d d.C L g y) (yx : le y x)
    (point : ∀ x a b, ap f x a → ap g x b → le a b)
    (unit : ∀ x b, ap g x b → le b d.I) :
    d.AE L (fun i => ∀ a b, ap f i a → ap g i b → a = b) := by
  have : Nonempty M := ⟨d.z⟩
  let R (n t : M) := ∃ k, IU842.e k d.w ∧ separated f g n k t
  have zero (n : M) (nn : d.N n) : read L (R n) d.O := by
    obtain ⟨Z,_,lz,off⟩ := nullFamily h hl (separated f g n)
      (graphBinary (by fm)) (fun k nk =>
        strictLayerNull h hl.1 ff fg vx vy yx point unit ⟨n,nn⟩ ⟨k,nk⟩)
    obtain ⟨b,eb⟩ := (zf842 h.zf).sep d.C (R n) (by fm)
    refine ⟨b,fun i => (eb i).trans ⟨And.right,?_⟩,subNull h hl.1.1 lz ?_⟩
    · rintro e
      have cp := e
      obtain ⟨_,_,_,_,_,_,ia,_⟩ := cp
      exact ⟨(apTyped ff.1 ia).1,e⟩
    · intro i ib
      obtain ⟨ic,k,nk,bad⟩ := (eb i).mp ib
      exact Classical.byContradiction (fun iz => off i ic iz k nk bad)
  apply (nullFamily h hl R (graphBinary (by fm)) zero).mono
  intro i _ no a b ia ib
  have na := (apTyped ff.1 ia).2
  have nb := (apTyped fg.1 ib).2
  obtain ⟨A,fa⟩ := realize h na
  obtain ⟨B,fb⟩ := realize h nb
  apply h.anti na nb (point _ _ _ ia ib)
  apply (valLe h fb fa).mpr
  apply NN.squeeze
  intro n
  have low' : low h nb.1 n.next ≤ high h na.1 n.next :=
    (gridLe _ _ _ _).mpr (le_of_not_gt fun lt => no _ n.next.nat
      ⟨_,(dig h.zf na.1 n.next).next.nat,(separatedIff h ff fg n.next _ ia ib).mpr
        ⟨NN.nextGt _,lt⟩⟩)
  refine (fb n.next).2.le.trans ?_
  rw [highEq]
  apply le_trans (add_le_add low' le_rfl)
  rw [highEq,add_assoc,← gridAdd,gridStep]
  exact add_le_add (fa n.next).1 (gridSmall h n)

theorem ordered (h : d.Inputs K) (hl : d.fair L) (A B a b : M)
    (_ : d.event A) (_ : d.event B) (inc : ∀ x y, ap A x y → ap B x y)
    (ra : d.row L K A a) (rb : d.row L K B b) :
    le a b ∧ (le b a → d.AE L (fun x => d.Null K (Data.diff (ap B x) (ap A x)))) := by
  obtain ⟨f,ff,ef,vx⟩ := ra
  obtain ⟨g,fg,eg,vy⟩ := rb
  have point (x u v : M) (xu : ap f x u) (xv : ap g x v) : le u v := by
    obtain ⟨s,es,su⟩ := (ef _ _ (apTyped ff.1 xu).1).mp xu
    obtain ⟨t,et,tv⟩ := (eg _ _ (apTyped fg.1 xv).1).mp xv
    exact (regularity h).mono K h.prior.1 _ _ _ _ su tv
      (fun y ys => (et _).mpr (inc _ _ ((es _).mp ys)))
  have unit (x v : M) (xv : ap g x v) : le v d.I := by
    obtain ⟨_,_,tv⟩ := (eg _ _ (apTyped fg.1 xv).1).mp xv
    exact (regularity h).mono K h.prior.1 _ _ _ _ tv h.prior.2 (apTyped h.prior.1.1.1 tv).1
  refine ⟨valueMono h hl.1.1 ff fg vx vy point,fun ba => ?_⟩
  apply (equalSections h hl ff fg vx vy ba point unit).mono
  intro x xc eq
  obtain ⟨u,⟨nu,xu⟩,_⟩ := ff.2 _ xc
  obtain ⟨v,⟨_,xv⟩,_⟩ := fg.2 _ xc
  obtain rfl := eq _ _ xu xv
  obtain ⟨s,es,su⟩ := (ef _ _ xc).mp xu
  obtain ⟨t,et,tu⟩ := (eg _ _ xc).mp xv
  have z := zf842 h.zf
  obtain ⟨m,c⟩ := toCuts h (allNamed h.zf d.Y) h.prior.1.1
  have lm := (c.law h (z.fullField d.Y)).mp h.prior.1
  obtain ⟨u',mu,_⟩ := matchExists h nu
  obtain ⟨d',dz,ed⟩ := z.differenceNull (z.fullField d.Y) lm
    (c.forward h su mu) (c.forward h tu mu)
    (fun y ys => (et _).mpr (inc _ _ ((es _).mp ys)))
  exact ⟨d',c.backward h dz (matchZero h),fun y diff =>
    (ed _).mpr ⟨(et _).mpr diff.1,fun ys => diff.2 ((es _).mp ys)⟩⟩
end
end IU841.Link
