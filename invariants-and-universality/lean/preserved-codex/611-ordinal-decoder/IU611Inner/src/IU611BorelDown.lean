import IU611BorelBase

/-! Absolute evaluation and transfer of an actual real-bounded tree. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open IU16410
namespace IU611.L
universe u
variable {M N : Sets.{u}} [zm : ZF M] [zn : ZF N]
variable (j : Inclusion N M)
variable {a b c d r f i x y t s : N.obj}

variable {j} {l n u v : N.obj}

theorem wordIff : Word M (j.up d) (j.up s) ↔ Word N d s := by
  rw [Word,←j.omega]
  constructor
  · rintro ⟨k,hk,m⟩
    obtain ⟨i,hi,rfl⟩ := (j.members _ _).mp hk
    exact ⟨_,hi,j.mapDown m⟩
  rintro ⟨i,hi,m⟩
  exact ⟨_,j.mem.mpr hi,j.mapUp m⟩

theorem childIff : Child M (j.up d) (j.up s) (j.up t) ↔ Child N d s t := by
  rw [Child,←j.omega,j.sub]
  constructor
  · rintro ⟨sub,k,hk,m,p⟩
    obtain ⟨i,hi,rfl⟩ := (j.members _ _).mp hk
    rw [←j.succ] at p
    exact ⟨sub,_,hi,j.mapDown m,j.mapDown p⟩
  rintro ⟨sub,i,hi,m,p⟩
  exact ⟨sub,_,j.mem.mpr hi,j.mapUp m,by rw [←j.succ];exact j.mapUp p⟩

theorem treeDown (h : SyntaxTree M (j.up d) (j.up t) (j.up l) (j.up f) (j.up n))
    (g : GraphOn N f l) : SyntaxTree N d t l f n := by
  obtain ⟨od,root,word,sub,wf,lt,nt,_,leaf,neg⟩ := h
  rw [←j.empty,j.mem] at root
  have ord : N.Ordinal d := by
    refine ⟨j.trans.mp od.1,fun _ k => j.trans.mp (od.2.1 _ (j.mem.mpr k)),?_⟩
    intro x y hx hy
    exact (od.2.2 _ _ (j.mem.mpr hx) (j.mem.mpr hy)).imp j.injective
      (Or.imp j.mem.mp j.mem.mp)
  refine ⟨ord,root,fun _ h => wordIff.mp (word _ (j.mem.mpr h)),
    fun _ h _ k p => j.mem.mp (sub _ (j.mem.mpr h) _ (wordIff.mpr k) (j.sub.mpr p)),?_,
    j.sub.mp lt,j.sub.mp nt,g,?_,?_⟩
  · intro b q ne
    obtain ⟨x,hx,k⟩ := wf _ (j.sub.mpr q) (fun e => ne (j.injective (e.trans j.empty.symm)))
    obtain ⟨i,hi,rfl⟩ := (j.members _ _).mp hx
    exact ⟨_,hi,fun _ h e => k _ (j.mem.mpr h) (childIff.mpr e)⟩
  · intro x hx
    obtain ⟨w,k⟩ := leaf _ (j.mem.mpr hx)
    rw [j.evaluate g hx,←j.omega] at w
    exact ⟨wordIff.mp w,fun _ h e => k _ (j.mem.mpr h) (childIff.mpr e)⟩
  intro x hx
  obtain ⟨ne,y,hy,k,m⟩ := neg _ (j.mem.mpr hx)
  obtain ⟨i,hi,rfl⟩ := (j.members _ _).mp hy
  exact ⟨fun h => ne (j.mem.mpr h),_,hi,childIff.mp k,fun _ h e =>
    j.injective (m _ (j.mem.mpr h) (childIff.mpr e))⟩

theorem evaluationDown (g : GraphOn N f l)
    (h : Evaluation M (j.up d) (j.up t) (j.up l) (j.up f) (j.up n) (j.up x) (j.up v)) :
    Evaluation N d t l f n x v := by
  refine ⟨j.sub.mp h.1,fun s hs => ?_⟩
  rw [←j.mem,h.2 _ (j.mem.mpr hs),j.mem,j.mem]
  refine or_congr (and_congr_right fun hl => ?_) (or_congr
    (and_congr_right fun _ => ?_) (and_congr_right fun _ => and_congr_right fun _ => ?_))
  · rw [j.evaluate g hl,j.sub]
  · constructor
    · rintro ⟨u,hu,c,k⟩
      obtain ⟨i,hi,rfl⟩ := (j.members _ _).mp hu
      exact ⟨_,hi,childIff.mp c,fun e => k (j.mem.mpr e)⟩
    rintro ⟨i,hi,c,k⟩
    exact ⟨_,j.mem.mpr hi,childIff.mpr c,fun e => k (j.mem.mp e)⟩
  constructor
  · rintro ⟨u,hu,c,k⟩
    obtain ⟨i,hi,rfl⟩ := (j.members _ _).mp hu
    exact ⟨_,hi,childIff.mp c,j.mem.mp k⟩
  rintro ⟨i,hi,c,k⟩
  exact ⟨_,j.mem.mpr hi,childIff.mpr c,j.mem.mpr k⟩

theorem Shared.realImageDown (h : Shared j c) (od : N.Ordinal d)
    (small : RealImage M (j.up c) (j.up d)) : RealImage N c d := by
  by_cases e : d = N.empty
  · exact (realSelf c).sub fun _ k => (zn.empty_spec _ (e ▸ k)).elim
  obtain ⟨_,hf,o⟩ := small.total (fun k => e (j.injective (k.trans j.empty.symm)))
  obtain ⟨_,g,k,_⟩ := h.surjection od hf o
  exact ⟨_,_,subsetInj (subRefl _),g,k⟩

theorem Shared.borel (h : Shared j c) (ad : AD N) (k : BoundedCode M (j.up a) (j.up c)) :
    InfinityBorel N a := by
  obtain ⟨D,T,L,F,G,sm,syntax',e⟩ := k
  obtain ⟨d,od,rfl⟩ := h.ordinals _ syntax'.1
  have small := h.realImageDown od sm
  obtain ⟨u,hu⟩ := wordsExist d
  have q := wordsReal h.cantor ad small hu
  have sub : M.sub T (j.up u) := fun _ k => (h.words small hu _).mpr (syntax'.2.2.1 _ k)
  obtain ⟨t,rfl⟩ := imageFull j q h.full _ sub
  have qt := q.sub (j.sub.mp sub)
  have full := imageFull j qt h.full
  obtain ⟨_,_,_,_,_,lt,nt,g,leaf,_⟩ := id syntax'
  obtain ⟨l,rfl⟩ := full _ lt
  obtain ⟨n,rfl⟩ := full _ nt
  obtain ⟨w,hw⟩ := wordsExist N.omega
  have nat := (omegaSmall N).real h.cantor
  have m : M.Map F (j.up l) (j.up w) := by
    refine ⟨g.1,fun s hs => ⟨(h.words nat hw _).mpr ?_,g.2 _ hs⟩⟩
    rw [j.omega]
    exact (leaf _ hs).1
  obtain ⟨f,hf,rfl⟩ := h.function (qt.sub (j.sub.mp lt)) (wordsReal h.cantor ad nat hw) m
  refine ⟨d,t,l,f,n,treeDown syntax' (graph hf),fun x hx => ?_⟩
  obtain ⟨v,hv,p⟩ := e (j.up x) (by rw [Baire,←j.omega];exact j.mapUp hx)
  obtain ⟨w',rfl⟩ := full _ hv.1
  rw [←j.empty,j.mem,j.mem] at p
  exact ⟨_,evaluationDown (graph hf) hv,p⟩

end IU611.L
