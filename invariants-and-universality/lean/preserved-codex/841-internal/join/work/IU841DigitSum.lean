import IU841CountAdd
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


def ReadsDigit (f F i : M) := ∀ x a, ap f x a → ∀ j, ap F x j ↔ ap a i j

theorem digitCounts {u v : NatI h.zf → Money h.zf} {i : NatI h.zf}
    (c : Coupled d (allY X) L m) (lm : IU842.law d.z d.w (allY X) m)
    (ff : fn (el X) d.num f) (read : ReadsDigit f F i.val)
    (p : Layers h X L f i u) (q : Sums h.zf u v) : Counts h.zf X m F u v := by
  refine ⟨q,fun j A a => p.mass c lm j ?_⟩
  intro x
  refine (a x).trans (and_congr_right fun xx => ?_)
  obtain ⟨b,⟨_,xb⟩,_⟩ := ff.2 _ xx
  exact ⟨fun ⟨k,xk,jk⟩ => ⟨b,k,xb,(read _ _ xb _).mp xk,jk⟩,
    fun ⟨y,k,xy,yk,jk⟩ => ⟨k,(read _ _ xy _).mpr yk,jk⟩⟩

theorem countCompare (lm : IU842.law d.z d.w (allY X) m)
    (ff : fn (el X) d.N F) (fg : fn (el X) d.N G)
    (c : Counts z X m F u v) (q : Counts z X m G w r')
    (i j : NatI z) (e : ∀ (x : M) (a b : NatI z),
       ap F x a.val → ap G x b.val → i < a → j < b) : u i ≤ w j := by
  obtain ⟨A,aa⟩ := aboveExists z X F i.val
  obtain ⟨B,bb⟩ := aboveExists z X G j.val
  rw [← c.level _ _ aa,← q.level _ _ bb]
  apply (zf842 z).massMono lm _ (fun _ y => ((bb _).mp y).1)
  intro x xa
  obtain ⟨xx,a,fa,ia⟩ := (aa _).mp xa
  obtain ⟨b,⟨nb,gb⟩,_⟩ := fg.2 _ xx
  exact (aboveRead fg bb gb).mpr (e x ⟨a,(apTyped ff.1 fa).2⟩ ⟨b,nb⟩ fa gb ia)

theorem digitSumGraph (h : d.Inputs K) (ff : fn (el X) d.N F) (fg : fn (el X) d.N G) :
    ∃ H, fn (el X) d.N H ∧ ∀ (x : M) (a b : NatI h.zf),
      ap F x a.val → ap G x b.val → ap H x (a+b).val := by
  have : Nonempty M := ⟨d.z⟩
  have Z := zf842 h.zf
  obtain ⟨H,fh,eh⟩ := Z.assign X
    (fun x r => ∃ a b, IU842.G F x a ∧ IU842.G G x b ∧ IU842.nsum d.z d.w a b r)
    (by fm) d.N (by
      intro x xx
      obtain ⟨a,⟨na,xa⟩,_⟩ := ff.2 _ xx
      obtain ⟨b,⟨nb,xb⟩,_⟩ := fg.2 _ xx
      refine ⟨_,⟨a,b,xa,xb,NN.add (⟨a,na⟩ : NatI h.zf) ⟨b,nb⟩⟩,?_⟩
      rintro y ⟨j,k,xj,xk,p⟩
      rw [apUnique ff xj xa,apUnique fg xk xb] at p
      exact Z.sumUnique p (NN.add _ _))
    (fun _ _ _ ⟨_,_,_,_,a⟩ => a.1)
  exact ⟨H,fn842.mp fh,fun _ a b xa xb =>
    (eh _ _).mpr ⟨(apTyped ff.1 xa).1,_,_,xa,xb,NN.add a b⟩⟩

theorem digitCarry (h : d.Inputs K) (ff : fn (el X) d.num f)
    (fg : fn (el X) d.num g) (fs : fn (el X) d.num s)
    (point : ∀ x a b c, ap f x a → ap g x b → ap s x c → d.plus a b c ∧ le c d.I)
    (i : NatI h.zf) (ef : ReadsDigit f F i.val) (eg : ReadsDigit g G i.val)
    (es : ReadsDigit s H i.val) (fF : fn (el X) d.N F)
    (x : M) (a b c : NatI h.zf) (xa : ap F x a.val) (xb : ap G x b.val) (xc : ap H x c.val) :
    a+b ≤ c ∧ c ≤ (a+b).next ∧ c ≤ Dn h i := by
  have xx := (apTyped fF.1 xa).1
  obtain ⟨r,⟨_,xr⟩,_⟩ := ff.2 _ xx
  obtain ⟨t,⟨_,xt⟩,_⟩ := fg.2 _ xx
  obtain ⟨v,⟨_,xv⟩,_⟩ := fs.2 _ xx
  obtain ⟨plus,unit⟩ := point _ _ _ _ xr xt xv
  have vc := (es _ _ xv _).mp xc
  obtain ⟨j,na,e⟩ := plus.2.2.2 _ _ _ _ ((ef _ _ xr _).mp xa) ((eg _ _ xt _).mp xb) vc
  obtain rfl := addUnique h.zf na (addVal h.zf a b)
  refine ⟨?_,?_,unit _ _ _ vc (digitAt h.zf h.unitCode.1.1 i)⟩
  · exact e.elim (fun eq => (NN.ext eq).le)
      (fun sj => (NN.nextGt _).le.trans (nextEq h.zf sj).le)
  · exact e.elim (fun eq => (NN.ext eq).ge.trans (NN.nextGt _).le)
      (fun sj => (nextEq h.zf sj).ge)
end
end IU841.Link
