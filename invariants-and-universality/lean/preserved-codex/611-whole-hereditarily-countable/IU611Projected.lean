import IU611Images

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

variable {o : Bool}
variable (seq : Sequence J R A U h d e)
    (full : ∀ i, N.mem i N.omega → FullAt J i)
variable (world : World N C R A U S G B' T)
include seq full world

theorem atStage (x y : M.obj) (o : Bool) (hn : M.mem n M.omega) :
    ∃ P, N.mem P (space N o G T) ∧ Bounds M o h x y n (J.up P) ∧
      (∀ q, Bounds M o h x y n q → M.sub (J.up P) q) ∧
      (o = true → ∀ a b, N.atPair P a b → N.atPair R a b) := by
  obtain ⟨i,hi⟩ := prefixExists x n
  obtain ⟨j,hj⟩ := prefixExists y n
  have hn' := hn
  rw [←J.omega] at hn'
  obtain ⟨m,hm,rfl⟩ := (J.members _ _).mp hn'
  obtain ⟨p,hp,t⟩ := seq.levels m hm
  obtain ⟨I,u,rfl⟩ := full _ hm _ hi.sub
  obtain ⟨K,v,rfl⟩ := full _ hm _ hj.sub
  obtain ⟨P,mp,e⟩ := stageImageExists world o hm hp u v
  have k := imageUp J e
  rw [t] at k
  refine ⟨P,mp,?_,?_,?_⟩
  · intro a b s
    obtain ⟨_,_,mf,mg,l,ia,jb⟩ := (seenIff seq hn hi hj).mp s
    exact (k _).mpr ⟨_,_,_,_,mf,mg,l,ia,jb,rfl⟩
  · intro q w l ml
    obtain ⟨_,_,_,_,mf,mg,l,ia,jb,rfl⟩ := (k _).mp ml
    exact w _ _ ((seenIff seq hn hi hj).mpr ⟨_,_,mf,mg,l,ia,jb⟩)
  rintro rfl a b w
  obtain ⟨f,g,x,y,mf,_,l,i,j,s⟩ := (e _).mp w
  obtain ⟨rfl,rfl⟩ := orderedEq.mp s
  change f = g at l
  subst g
  exact (hp.2.2 _ mf).2 _ _ _ _ i j

theorem followMeets (co : o = true → Tail M x y m)
    (dense : ∀ D, Dense N (space N o G T) D → ∃ P, N.mem P D ∧ Follow J o h x y m P) :
    Meets N (space N o G T) (Follow J o h x y m) := by
  refine ⟨?_,?_,dense⟩
  · rintro p q _ _ ⟨i,hi,s,b⟩ t
    exact ⟨i,hi,s,fun _ _ u => J.sub.mpr t _ (b _ _ u)⟩
  rintro p q _ _ ⟨i,hi,s,b⟩ ⟨j,hj,t,c⟩
  obtain ⟨n,hn,u,v⟩ := maxNat hi hj
  obtain ⟨a,ma,bn,k,_⟩ := atStage seq full world x y o hn
  have go {j} (l : M.sub m j) (r : o = true) : Tail M x y j :=
    fun _ h e => co r _ h (fun i => e (l _ i))
  exact ⟨a,ma,⟨n,hn,fun _ h => u _ (s _ h),bn⟩,
    J.sub.mp (k _ (later seq full hi (go s) b hn u)),
    J.sub.mp (k _ (later seq full hj (go t) c hn v))⟩

end IU611.Fusion
