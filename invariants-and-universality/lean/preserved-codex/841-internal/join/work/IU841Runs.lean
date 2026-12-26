import IU841Iterated
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y v : M}


open IU842 (allY)
variable {f g s X L m a : M}


def Run (d : Data M) (f n s : M) :=
  ∃ k, IU842.succ n k ∧ IU842.fn s (IU842.members k) (IU842.cut d.z d.w) ∧
    IU842.G s d.z d.z ∧ ∀ i, IU842.e i n →
      ∃ j b c t, IU842.succ i j ∧ IU842.G s i b ∧ IU842.G s j c ∧
        IU842.G f i t ∧ IU842.plus d.z d.w b t c

theorem start (h : d.ZF) (f : M) : ∃ s, Run d f d.z s := by
  have z := zf842 h
  have emp : IU842.fn d.z (IU842.members d.z) (IU842.cut d.z d.w) :=
    ⟨fun _ q => (z.empty _ q).elim,fun _ q => (z.empty _ q).elim⟩
  obtain ⟨s,fs,e⟩ := z.appendGraph emp h.one z.zeroCut
  exact ⟨s,_,h.one,fs,(e _ _).mpr (.inr ⟨rfl,rfl⟩),fun _ q => (z.empty _ q).elim⟩

theorem extendRun (h : d.ZF) {n j : M} (ff : IU842.fn f (IU842.N d.w) (IU842.cut d.z d.w))
    (nn : d.N n) (sj : sc n j) (rs : Run d f n s) :
    ∃ u, Run d f j u ∧ sub s u := by
  have z := zf842 h
  obtain ⟨k,sk,fs,sz,add⟩ := rs
  have kj := h.unique sk sj
  subst k
  obtain ⟨l,_,sl⟩ := z.next (z.nextMem nn sj)
  obtain ⟨a,na⟩ := fs.val ((sj _).mpr (.inr rfl))
  obtain ⟨b,nb⟩ := ff.val nn
  obtain ⟨c,pc,_⟩ := z.plusExists (fs.typed na).2 (ff.typed nb).2
  obtain ⟨u,fu,eu⟩ := z.appendGraph fs sl pc.1
  have su : IU842.sub s u := z.relSub fs.1 (fun _ _ q => (eu _ _).mpr (.inl q))
  refine ⟨u,⟨_,sl,fu,IU842.G.liftSub su sz,?_⟩,su⟩
  intro i ij
  rcases (sj _).mp ij with t|rfl
  · obtain ⟨j',b,c,r,sj',ib,jc,ir,bc⟩ := add i t
    exact ⟨j',b,c,r,sj',IU842.G.liftSub su ib,IU842.G.liftSub su jc,ir,bc⟩
  · exact ⟨j,a,c,b,sj,IU842.G.liftSub su na,(eu _ _).mpr (.inr ⟨rfl,rfl⟩),nb,pc⟩

theorem runAgrees (h : d.ZF) {n t : M} (ff : IU842.fn f (IU842.N d.w) (IU842.cut d.z d.w))
    (nn : d.N n) (rs : Run d f n s) (rt : Run d f n t) {x y : M}
    (sx : ap s n x) (ty : ap t n y) : x = y := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h
  obtain ⟨k,sk,fs,sz,bs⟩ := rs
  obtain ⟨l,sl,ft,tz,bt⟩ := rt
  apply z.induct (fun i => ∀ u v, IU842.G s i u → IU842.G t i v → u = v)
    (by fm) (fun _ _ a b => (apUnique (fn842.mp fs) a sz).trans
      (apUnique (fn842.mp ft) tz b)) _ n nn x y sx ty
  intro i j ni sj ih u v ju jv
  have inn : E i n := by
    rcases (sk _).mp (fs.typed ju).1 with jm|rfl
    · exact z.transNat nn j jm i ((sj _).mpr (.inr rfl))
    · exact (sj _).mpr (.inr rfl)
  obtain ⟨j',a,b,c,sj',ia,jb,ic,p⟩ := bs i inn
  obtain ⟨j'',w,e,r,sj'',iw,je,ir,q⟩ := bt i inn
  have e1 := h.unique sj' sj
  have e2 := h.unique sj'' sj
  subst j' j''
  rw [ih _ _ ia iw,ff.unique ic ir ni] at p
  exact (apUnique (fn842.mp fs) ju jb).trans ((z.plusUnique p q).trans
    (apUnique (fn842.mp ft) je jv))

theorem sumTrace (h : d.ZF) (ff : IU842.fn f (IU842.N d.w) (IU842.cut d.z d.w)) :
    ∃ g, IU842.fn g (IU842.N d.w) (IU842.cut d.z d.w) ∧
      ∀ n t, ap g n t ↔ d.N n ∧ ∃ s, Run d f n s ∧ ap s n t := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h
  have ex := z.induct (fun n => ∃ s, Run d f n s) (by fm) (start h f) (by
    rintro n j nn sj ⟨s,rs⟩
    obtain ⟨u,ru,_⟩ := extendRun h ff nn sj rs
    exact ⟨u,ru⟩)
  exact z.assign d.w (fun n t => ∃ s, Run d f n s ∧ IU842.G s n t) (by fm)
    (IU842.cut d.z d.w) (by
      intro n nn
      obtain ⟨s,rs⟩ := ex n nn
      have copy := rs
      obtain ⟨k,sk,fs,_⟩ := copy
      obtain ⟨v,nv⟩ := fs.val ((sk _).mpr (.inr rfl))
      exact ⟨v,⟨s,rs,nv⟩,fun _ ⟨_,rt,ny⟩ => runAgrees h ff nn rt rs ny nv⟩)
    (fun _ _ _ ⟨_,⟨_,_,fs,_⟩,nv⟩ => (fs.typed nv).2)
end
end IU841.Link
