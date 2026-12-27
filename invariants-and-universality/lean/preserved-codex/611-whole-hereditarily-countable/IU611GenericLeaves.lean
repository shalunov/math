import IU611GenericTruth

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

structure Records (J : Inclusion N M) (G : N.obj) (a : N.obj → Prop) (x y : M.obj) : Prop where
  total : ∀ i, N.mem i N.omega → ∃ p j k, N.mem p G ∧ a p ∧
    N.mem j N.two ∧ N.mem k N.two ∧ Locks N p i j k
  sound : ∀ p i j k, N.mem p G → a p → N.mem i N.omega → Locks N p i j k →
    M.atPair x (J.up i) (J.up j) ∧ M.atPair y (J.up i) (J.up k)

theorem digitDown (J : Inclusion N M) (h : Digit M (J.up I) (J.up K) (J.up L')) :
    Digit N I K L' := by
  rcases h with ⟨e,m⟩|⟨e,_,rfl,w⟩
  · exact .inl ⟨J.injective (e.trans J.empty.symm),J.injective m⟩
  refine .inr ⟨J.injective (e.trans (oneUp J).symm),_,rfl,J.injective ?_⟩
  rw [J.succ,J.succ];exact w

theorem lockDown (J : Inclusion N M) (a : Locks M (J.up P) (J.up I) (J.up K) (J.up L')) :
    Locks N P I K L' := by
  intro x y e
  obtain ⟨u,v⟩ := a _ _ (J.edge.mpr e)
  exact ⟨J.edge.mp u,J.edge.mp v⟩

theorem chainRecords (hc : Cantor M c) (ch : GenericChain M (J.up G) h p f)
    (res : Resolves M f) (lim : Limits M c f x y) : Records J G (Visits J f) x y := by
  constructor
  · intro i hi
    have b : M.mem (J.up i) M.omega := J.omega ▸ J.mem.mpr hi
    obtain ⟨_,_,hj,hk,n,w,hn,e,l⟩ := res.1 _ b
    rw [←twoUp J] at hj hk
    obtain ⟨_,a,rfl⟩ := (J.members _ _).mp hj
    obtain ⟨_,b,rfl⟩ := (J.members _ _).mp hk
    obtain ⟨P,m,u⟩ := (J.members _ _).mp (ch.1.2 _ hn).1
    rw [(val (graph ch.1) e).2,←u] at l
    exact ⟨P,_,_,m,⟨_,hn,by rw [u];exact fun _ v => v⟩,a,b,lockDown J l⟩
  rintro P i j k _ ⟨n,hn,e⟩ hi l
  have b : M.mem (J.up i) M.omega := J.omega ▸ J.mem.mpr hi
  have w := lim.2.2.2 (J.up i) (J.up j) (J.up k) b
    ⟨_,_,hn,(ch.1.2 _ hn).2,fun _ _ r => lockUp J l _ _ (e _ r)⟩
  exact ⟨w.1 ▸ (((hc _).mp lim.1).2 _ b).2,w.2 ▸ (((hc _).mp lim.2.1).2 _ b).2⟩

variable {a' : N.obj → Prop}

theorem recordsLeaf (h : Meets N G a') (r : Records J G a' x y)
    (zip : Zip M x y w) (lab : Word N N.omega W) :
    Hit N G a' (fun p => Opposes N G p (ErrorAt N W)) ↔ M.sub (J.up W) w := by
  rw [negHit h (by apply errorD <;> repeat' foStep)]
  obtain ⟨n,hn,f⟩ := lab
  constructor
  · intro ne t ht
    obtain ⟨_,e,rfl⟩ := (J.members _ _).mp ht
    obtain ⟨i,hi,rfl⟩ := f.1 _ e
    rw [J.ordered]
    have b := omegaTrans N _ hn _ hi
    have m : M.mem (J.up i) M.omega := J.omega ▸ J.mem.mpr b
    obtain ⟨p,j,k,hp,l,hj,hk,o⟩ := r.total _ b
    have good : Digit N j k (N.app W i) := Classical.byContradiction
      (fun u => ne ⟨_,hp,l,_,_,_,_,(f.2 _ hi).2,hj,hk,o,u⟩)
    obtain ⟨a,d⟩ := r.sound _ _ _ _ hp l b o
    have q := (zip.1.2 _ m).2
    have eq := (digitUp (J:=J) good).unique (zip.2 _ _ _ _ a d q)
    rw [eq]
    exact q
  rintro sub ⟨p,hp,h,_,_,_,_,v,_,_,o,ne⟩
  have b := omegaTrans N _ hn _ (val (graph f) v).1
  obtain ⟨a,d⟩ := r.sound _ _ _ _ hp h b o
  exact ne (digitDown J (zip.2 _ _ _ _ a d (sub _ (J.edge.mpr v))))

end IU611.Fusion
