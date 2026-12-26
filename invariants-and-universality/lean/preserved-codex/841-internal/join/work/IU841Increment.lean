import IU841Counts
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y r : M}


open IU842 (allY)
variable {f g s X L m a : M}


open IU842 (mass cyl)
variable {P p t A B D U H J : M}
variable {h : d.Inputs K}
variable {z : d.ZF} {u v w r' : NatI z → Money z} {F G H' : M}


def Before (T F i A : M) := ∀ x, IU842.e x A ↔ IU842.e x T ∧ ∃ j, IU842.G F x j ∧ IU842.e j i

def Bump (X T F G : M) :=
  ∀ x a b, ap F x a → ap G x b →
    (E x T → sc a b) ∧ (¬ E x T → a = b) ∧ E x X

theorem beforeTrace (z : d.ZF) (lm : IU842.law d.z d.w (allY X) m)
    {T : M} (tx : sub T X) (F : M) :
    ∃ a : NatI z → M, (∀ i, Before T F i.val (a i)) ∧
      tracked z (fun i => mass (zf842 z) m (a i)) := by
  have : Nonempty M := ⟨d.z⟩
  have Z := zf842 z
  have e (i : NatI z) : ∃ A, Before T F i.val A :=
    Z.sep T (fun x => ∃ j, IU842.G F x j ∧ IU842.e j i.val) (by fm)
  choose a ea using e
  have ax (i : NatI z) : sub (a i) X := fun _ v => tx _ (((ea i) _).mp v).1
  obtain ⟨f,ff,ef⟩ := Z.assign d.w (fun i r => ∃ A, Before T F i A ∧ IU842.G m A r)
    (by fm) (IU842.cut d.z d.w) (by
      intro i ni
      let k : NatI z := ⟨i,ni⟩
      refine ⟨_,⟨a k,ea k,Z.atMass lm (ax k)⟩,?_⟩
      rintro r ⟨B,b,br⟩
      have eq := Z.ext (x := B) (y := a k) fun x => (b x).trans (ea k x).symm
      subst B
      exact (Z.valMass lm br).symm)
    (fun _ _ _ ⟨_,_,ar⟩ => (lm.1.typed ar).2)
  exact ⟨a,ea,f,ff,fun i => (ef _ _).mpr ⟨i.nat,a i,ea i,Z.atMass lm (ax i)⟩⟩

theorem bumpStep {T : M} (lm : IU842.law d.z d.w (allY X) m) (tx : sub T X)
    (ff : fn (el X) d.N F) (fg : fn (el X) d.N G)
    (c : Counts z X m F u v) (q : Counts z X m G w r')
    (b : Bump X T F G) (i : NatI z)
    (a : Before T F i.val A) (a' : Before T F i.next.val B) :
    u i + mass (zf842 z) m B = mass (zf842 z) m A + w i := by
  have : Nonempty M := ⟨d.z⟩
  have Z := zf842 z
  obtain ⟨D,ed⟩ := Z.sep T (fun x => IU842.G F x i.val) (by fm)
  have dx : sub D X := fun _ v => tx _ ((ed _).mp v).1
  have split := Z.massSplit lm (a := A) (b := D) (c := B)
    (fun _ v => tx _ ((a _).mp v).1) dx (fun _ v => tx _ ((a' _).mp v).1) (by
      intro x xa xd
      obtain ⟨_,j,xj,ji⟩ := (a x).mp xa
      exact Z.irreflexive _ (apUnique ff xj ((ed x).mp xd).2 ▸ ji)) (by
      intro x
      rw [a',a,ed]
      constructor
      · rintro ⟨xt,j,xj,hj⟩
        exact ((i.step _).mp hj).elim (fun ji => .inl ⟨xt,j,xj,ji⟩) (fun e => .inr ⟨xt,e ▸ xj⟩)
      · rintro (⟨xt,j,xj,ji⟩|⟨xt,xi⟩)
        · exact ⟨xt,j,xj,(i.step _).mpr (.inl ji)⟩
        · exact ⟨xt,_,xi,NN.nextGt i⟩)
  obtain ⟨H,eh⟩ := aboveExists z X F i.val
  obtain ⟨J,ej⟩ := aboveExists z X G i.val
  have ext := Z.massSplit lm (a := H) (b := D) (c := J)
    (fun _ v => ((eh _).mp v).1) dx (fun _ v => ((ej _).mp v).1)
    (fun x xh xd => Z.irreflexive _ ((aboveRead ff eh ((ed x).mp xd).2).mp xh)) (by
      intro x
      by_cases xx : E x X
      · obtain ⟨y,⟨_,xy⟩,_⟩ := ff.2 x xx
        obtain ⟨r,⟨_,xr⟩,_⟩ := fg.2 x xx
        rw [eDef x J,eDef x H,aboveRead fg ej xr,aboveRead ff eh xy,ed]
        by_cases xt : E x T
        · rw [(b x _ _ xy xr).1 xt]
          have e : IU842.G F x i.val ↔ i.val = y :=
            ⟨fun t => apUnique ff t xy,fun t => t.symm ▸ xy⟩
          rw [e,eDef x T,and_iff_right xt]
        · rw [(b x _ _ xy xr).2.1 xt]
          exact (or_iff_left (fun t => xt t.1)).symm
      · exact iff_of_false (fun xj => xx ((ej _).mp xj).1)
          (fun e => xx (e.elim (fun xh => ((eh _).mp xh).1) (dx _))))
  rw [c.level _ _ eh,q.level _ _ ej] at ext
  rw [← split,← ext,add_left_comm]

theorem bumpSum {T : M} (lm : IU842.law d.z d.w (allY X) m) (tx : sub T X)
    (ff : fn (el X) d.N F) (fg : fn (el X) d.N G)
    (c : Counts z X m F u v) (q : Counts z X m G w r')
    (b : Bump X T F G) (n : NatI z)
    (lt : ∀ x y, E x T → ap F x y → E y n.val) :
    v n + mass (zf842 z) m T = r' n := by
  have Z := zf842 z
  obtain ⟨a,ea,tr⟩ := beforeTrace z lm tx F
  have full : a n = T := by
    refine Z.ext fun x => (ea n x).trans ⟨And.left,fun xt => ?_⟩
    obtain ⟨y,⟨_,xy⟩,_⟩ := ff.2 _ (tx x xt)
    exact ⟨xt,y,xy,lt _ _ xt xy⟩
  have empty : a 0 = d.z := Z.ext fun x => iff_of_false (by
    intro e
    obtain ⟨_,j,_,jz⟩ := (ea 0 x).mp e
    exact Z.empty j jz) (Z.empty _)
  rw [← full]
  apply trackEq z (trackedAdd z c.sum.tr tr) q.sum.tr n
  · rw [empty,Z.massZero lm,c.sum.zero,q.sum.zero,zero_add]
  intro i _ ih
  rw [c.sum.next,q.sum.next,← ih,add_assoc,add_assoc,
    bumpStep lm tx ff fg c q b i (ea i) (ea i.next)]
end
end IU841.Link
