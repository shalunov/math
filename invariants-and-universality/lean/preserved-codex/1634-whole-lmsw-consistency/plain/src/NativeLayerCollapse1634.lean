import NativeLayer1634

/-! A projected lower bound captures all possible values of an arbitrary
map from a ground set of size at most aleph-one. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

open IU1634.Syntax.LMSW (tri)
variable {P Q : Poset V} {o a : V.obj} {G : Set V.obj}

def Bounded (P : Poset V) (o a A B p : V.obj) :=
  ∃ C, V.AtMost C V.omegaOne ∧ ∀ x y z, V.mem x A → V.mem y B → Refines P z p →
    mark P o a z x y → V.mem y C

theorem boundedDP (c : Coded V P) (o a A B : V.obj) :
    DP (singleC V) (Bounded P o a A B) := by
  unfold Bounded
  apply DP.some
  apply DP.both (DP.bound (DF.here _) (DF.const _ _))
  apply DP.every
  apply DP.every
  apply DP.every
  apply DP.imp
  · slots1634
  apply DP.imp
  · slots1634
  apply DP.imp (refinesDP c (DF.here _) (DF.input _).up.up.up.up)
  apply DP.imp (markDP c _ _ (DF.here _) (DF.here _).up.up (DF.here _).up)
  slots1634

theorem Layer.bound_below (l : Layer P Q) (v : Scale V) (c : Coded V P) (d : Coded V Q)
    (cl : ClosedAt Q V.omegaOne) (sz : V.AtMost A V.omegaOne)
    (hp : P.valid p) (u : Misses P (doubleMark P o a A B) p) :
    ∃ z, Refines P z p ∧ Bounded P o a A B z := by
  obtain ⟨S,s,r,m⟩ := l.maximal_items c d p o a A B
  have count := l.item_bound v sz s r
  obtain ⟨C,e,j⟩ := image_sub (resDF V) S B (fun _ h => (s _ h).2.2.2.1)
  obtain ⟨D,_,t,_⟩ := d
  obtain ⟨Y,g,y⟩ := image_sub (F:=fun i => l.top (π₀ V i))
    (fun i => l.formula (fieldDF V false i)) S D
    (fun _ h => (t _).mpr (l.valid _ (s _ h).1.1))
  have down (i) (hi : V.mem i Y) : Refines Q i (l.top p) := by
    obtain ⟨_,h,rfl⟩ := (g _).mp hi
    exact l.mono _ _ (s _ h).1
  have chain : Descending Q Y := by
    intro x z hx hz
    obtain ⟨i,hi,rfl⟩ := (g _).mp hx
    obtain ⟨k,hk,rfl⟩ := (g _).mp hz
    by_cases eq : i = k
    · subst k
      exact .inl (self (l.valid _ (s _ hi).1.1))
    exact (r _ _ hi hk eq).1
  obtain ⟨w,b,low⟩ := cl _ (l.valid _ hp) _ (IU16410.ZFCModel.trans y count) down chain
  obtain ⟨z,zp,eq⟩ := l.lift _ _ hp b
  refine ⟨z,zp,C,IU16410.ZFCModel.trans j count,?_⟩
  intro x y t hx hy tz mark'
  obtain ⟨q,qt,clean⟩ := l.dense _ tz.1
  have qz := qt.trans tz
  have read := InName.mono mark' qt
  have choose := m _ _ _ (qz.trans zp) clean hx hy read
  by_contra no
  apply no
  apply (e _).mpr
  refine ⟨_,choose ?_,by simp only [res,tri,π₁_pair]⟩
  intro i hi
  simp only [Layer.apart,tri,arg,π₀_pair,π₁_pair]
  have qlow := l.mono _ _ qz
  rw [eq] at qlow
  refine ⟨.inl (qlow.trans (low _ ((g _).mpr ⟨_,hi,rfl⟩))),?_⟩
  rintro rfl ⟨a,aq,ai⟩
  have rec' := s _ hi
  apply u _ (ai.trans rec'.1)
  exact ⟨_,_,_,hx,hy,rec'.2.2.2.1,fun g => no ((e _).mpr ⟨_,hi,g.symm⟩),
    InName.mono read aq,InName.mono rec'.2.2.2.2 ai⟩

theorem Layer.second (l : Layer P Q) (v : Scale V) (c : Coded V P) (d : Coded V Q)
    (cl : ClosedAt Q V.omegaOne) (g : Generic P G) (h : o ∈ G) :
    (carrier c g o).Card (inc g o V.omegaTwo) := by
  have n := V.laws.omegaTwo_spec
  refine ⟨inc_ordinal c g h _ _ _ _ n.1.1,?_⟩
  intro i hi s
  obtain ⟨x,hx,rfl⟩ := (inc_members g h _ _).mp hi
  obtain ⟨f,m,_,onto⟩ := s
  obtain ⟨a,rfl⟩ := (readback g).2.1 f
  obtain ⟨p,hp,u⟩ := unique_cone c g h m
  obtain ⟨r,hr,C,z,k⟩ := g.meet_below hp
    (ground_decides c g (boundedDP c o a x V.omegaTwo))
    (fun _ i => l.bound_below v c d cl (next_low n hx) i.1 fun _ b => u _ (b.trans i))
  apply smaller n.1 n.2.1
  apply IU16410.ZFCModel.trans (sub_bound ?_) z
  intro y hy
  obtain ⟨t,ht,eq⟩ := onto (inc g o y) ((inc_mem c g h _ _).mpr hy)
  obtain ⟨w,hw,rfl⟩ := (inc_members g h _ _).mp ht
  obtain ⟨q,hq,j⟩ := (seen_mark c g h a w y).mp (eq ▸ (m.2 _ ht).2)
  obtain ⟨t,_,i,l⟩ := g.directed _ hr _ hq
  exact k w y t hw hy i (InName.mono j l)

end Lock
end
end IU1634.Native
