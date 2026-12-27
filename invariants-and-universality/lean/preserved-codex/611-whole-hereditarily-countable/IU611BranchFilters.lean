import IU611Projected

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

theorem tailMeets (dh : AllDense N T H) (se : Schedule M (J.up H) e)
    (hm : M.mem m M.omega) (tail : Tail M x y m) :
    Meets N T (Follow J true h x y m) := by
  apply followMeets seq full world (o:=true) (fun _ => tail)
  intro l dl
  obtain ⟨j,hj,s⟩ := se.2 _ (J.mem.mpr ((dh _).mpr dl))
  obtain ⟨n,hn,u,v⟩ := maxNat hm hj
  have w := s _ hn ((natLe hn hj).mpr v)
  have k := z.infinity.1.2 _ hn
  obtain ⟨i,hi⟩ := prefixExists x (M.succ n)
  obtain ⟨j,hj⟩ := prefixExists y (M.succ n)
  obtain ⟨p,hp,t⟩ := seq.joint n hn _ _ hi.sub hj.sub
  obtain ⟨q,hq,b⟩ := w _ hp
  obtain ⟨a,ha,rfl⟩ := (J.members _ _).mp hq
  refine ⟨_,ha,_,k,fun _ g => succMem.mpr (.inl (u _ g)),?_⟩
  intro x y r
  obtain ⟨f,g,mf,_,e,i,j⟩ := (seenIff seq k hi hj).mp r
  change f = g at e
  subst g
  exact b _ (t _ _ _ mf i j)

theorem splitMeets (dg : AllDense N G D) (sd : Schedule M (J.up D) d)
    (often : Often M x y) :
    Meets N G (Follow J false h x y M.empty) := by
  apply followMeets seq full world (o:=false) (by intro e;contradiction)
  intro l dl
  obtain ⟨j,hj,s⟩ := sd.2 _ (J.mem.mpr ((dg _).mpr dl))
  obtain ⟨n,hn,v,zero,one⟩ := often j hj
  have k := z.infinity.1.2 _ hn
  obtain ⟨i,hi⟩ := prefixExists x n
  obtain ⟨j,hj⟩ := prefixExists y n
  obtain ⟨p,hp,t⟩ := seq.cross n hn _ _ hi.sub hj.sub
  obtain ⟨q,hq,b⟩ := s _ hn v _ hp
  obtain ⟨a,ha,rfl⟩ := (J.members _ _).mp hq
  refine ⟨_,ha,_,k,fun _ g => False.elim (z.empty_spec _ g),?_⟩
  intro x y r
  obtain ⟨f,g,mf,mg,_,i,j⟩ := (seenIff seq k (hi.zero zero) (hj.one one)).mp r
  exact b _ (t _ _ _ _ mf mg i j)

end IU611.Fusion
