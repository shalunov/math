import IU841CylinderSplit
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
open IU842 (agrees cyl)
variable {l r' w D : M}


theorem probabilitySmall (h : d.Inputs K) (pl : d.prob d.C L) : Small d L := by
  intro x cx
  rw [apUnique pl.1.1 cx pl.2]
  exact fun _ _ _ ia ib => by rw [apUnique h.unitCode.1.1 ia ib]; exact subRefl _

theorem jointExchange (c : SquareChart h P f g p t l r') (hl : d.fair L)
    (lr : d.raw R) (sr : Small d R) (up : sub U P)
    (left : Joint d l r' L R U x) (right : Joint d r' l R L U y) : x = y := by
  have z := zf842 h.zf
  have sl := probabilitySmall h hl.1
  have ll := hl.1.1
  obtain ⟨m,lm,em⟩ := jointCuts h c.coords ll lr sl sr
  obtain ⟨q,lq,eq⟩ := jointCuts h c.coords.transpose lr ll sr sl
  obtain ⟨s,cs⟩ := toCuts h (allNamed h.zf d.C) ll.1
  have ls := (cs.law h (z.fullField d.C)).mp ll
  obtain ⟨e,le',tr⟩ := push h.zf ls c.chart.toSubset
  have fm' := fairMass h hl c.chart cs tr le'
  have mq : m = q := by
    apply z.cylDetermine (ad842 h.zf h.ad) c.chart.space lm lq
    intro n v V a b nn cv va vb
    have vp : sub V P := fun _ k => ((cv _).mp k).1
    obtain ⟨i,w,D,A,B,dd,da,ac,bc,rect⟩ := cylinderSplit c ⟨n,nn⟩ cv
    obtain ⟨u,⟨_,au⟩,_⟩ := ll.1.2 _ ac
    obtain ⟨s',⟨_,bs⟩,_⟩ := lr.1.2 _ bc
    have am := cutMassAt h cs ls au
    have share : mass z s A = grid h i 1 :=
      (pushMass h.zf ls le' tr (fun _ j => ((dd _).mp j).1) da).trans (fm' _ _ _ dd)
    rw [share] at am
    obtain ⟨x',j⟩ := jointExists h c.coords ll lr V
    obtain ⟨y',k⟩ := jointExists h c.coords.transpose lr ll V
    have equal := rectangleMatch h ll lr sl sr rect au bs i am j k
      (b := mass z m V) (e := mass z q V) (em _ _ vp j) (eq _ _ vp k)
    rw [← z.valMass lm va,← z.valMass lq vb,equal]
  subst q
  exact (matchBack h (mass z m U).ok).unique (em _ _ up left) (eq _ _ up right)

theorem squareExchange (h : d.Inputs K) (hl : d.fair L) (lr : d.raw R) (sr : Small d R)
    (ev : rel (el d.C) (el d.C) J) (left : d.row L R J x)
    (right : d.integral d.C R (fun y => read L (fun x => ap J x y)) y) : x = y := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨P,f,g,p,t,l,r',c⟩ := squareChart h
  obtain ⟨U,eu⟩ := (zf842 h.zf).sep P (fun w => ∃ i j, IU842.G l w i ∧
    IU842.G r' w j ∧ IU842.G J i j) (by fm)
  have up : sub U P := fun _ e => ((eu _).mp e).1
  have e (i j : M) : across l r' U i j ↔ ap J i j := by
    constructor
    · rintro ⟨w,wu,wi,wj⟩
      obtain ⟨_,a,b,wa,wb,ab⟩ := (eu _).mp wu
      obtain rfl := apUnique c.coords.fst wa wi
      obtain rfl := apUnique c.coords.snd wb wj
      exact ab
    · intro ij
      obtain ⟨w,wp,wi,wj⟩ := c.glue (apTyped ev ij).1 (apTyped ev ij).2
      exact ⟨w,(eu _).mpr ⟨wp,i,j,wi,wj,ij⟩,wi,wj⟩
  have e' (i j : M) : across r' l U i j ↔ ap J j i :=
    Iff.trans (b := across l r' U j i)
      ⟨fun ⟨w,wu,wi,wj⟩ => ⟨w,wu,wj,wi⟩,fun ⟨w,wu,wj,wi⟩ => ⟨w,wu,wi,wj⟩⟩ (e _ _)
  apply jointExchange c hl lr sr up
  · unfold Joint
    rw [show across l r' U = ap J from funext fun i => funext fun j => propext (e _ _)]
    exact left
  · unfold Joint
    rw [show across r' l U = fun i j => ap J j i from funext fun i => funext fun j => propext (e' _ _)]
    exact right
end
end IU841.Link
