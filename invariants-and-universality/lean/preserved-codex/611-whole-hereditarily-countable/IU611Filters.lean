import IU611Correlated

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

variable {a' : N.obj → Prop}

def Along (M : Sets.{u}) (g b i j k : M.obj) :=
  ∃ p, M.mem p g ∧ M.mem p b ∧ Locks M p i j k

theorem alongIff (a : ∀ p, N.mem p G → (a' p ↔ M.mem (J.up p) b)) :
    Along M (J.up G) b (J.up I) (J.up K) (J.up L') ↔
    Hit N G a' (fun p => Locks N p I K L') := by
  constructor
  · rintro ⟨_,m,w,l⟩
    obtain ⟨_,hp,rfl⟩ := (J.members _ _).mp m
    exact ⟨_,hp,(a _ hp).mpr w,lockDown J l⟩
  rintro ⟨_,hp,w,l⟩
  exact ⟨_,J.mem.mpr hp,(a _ hp).mp w,lockUp J l⟩

theorem liveAt (hc : Cantor M c) (live : Live M c g)
    (a : Locks M p i j k) (b : Locks M q i v w)
    (h : ∃ r, M.mem r g ∧ M.sub r p ∧ M.sub r q) : j = v ∧ k = w := by
  obtain ⟨_,hr,hp,hq⟩ := h
  obtain ⟨_,_,hx,hy,t⟩ := live _ hr
  obtain ⟨j,k⟩ := a _ _ (hp _ t)
  obtain ⟨v,w⟩ := b _ _ (hq _ t)
  have m := graph ((hc _).mp hx)
  have n := graph ((hc _).mp hy)
  exact ⟨(val m j).2.trans (val m v).2.symm,(val n k).2.trans (val n w).2.symm⟩

theorem coordinateFunctions (a : ∀ i, M.mem i M.omega →
    ∃ j k, M.mem j M.two ∧ M.mem k M.two ∧ Along M g b i j k)
    (u : ∀ i j k v w, M.mem i M.omega → M.mem j M.two → M.mem k M.two →
      M.mem v M.two → M.mem w M.two → Along M g b i j k → Along M g b i v w → j = v ∧ k = w) :
    ∃ x y, M.Map x M.omega M.two ∧ M.Map y M.omega M.two ∧
      ∀ i, M.mem i M.omega → Along M g b i (M.app x i) (M.app y i) := by
  obtain ⟨x,m,h⟩ := makeGraph (P:=fun i j => ∃ k, M.mem k M.two ∧ Along M g b i j k)
    (by apply L.D.binary;unfold Along Locks;repeat' foStep)
    (fun i hi => by obtain ⟨_,_,j,k,t⟩ := a i hi;exact ⟨_,j,_,k,t⟩)
    (fun _ i _ _ j v ⟨_,k,p⟩ ⟨_,w,q⟩ => (u _ _ _ _ _ i j k v w p q).1)
  obtain ⟨y,n,l⟩ := makeGraph (P:=fun i k => ∃ j, M.mem j M.two ∧ Along M g b i j k)
    (by apply L.D.binary;unfold Along Locks;repeat' foStep)
    (fun i hi => by obtain ⟨_,_,j,k,t⟩ := a i hi;exact ⟨_,k,_,j,t⟩)
    (fun _ i _ _ k w ⟨_,j,p⟩ ⟨_,v,q⟩ => (u _ _ _ _ _ i j k v w p q).2)
  refine ⟨_,_,m,n,?_⟩
  intro i hi
  obtain ⟨_,k,p⟩ := h _ hi
  obtain ⟨_,v,q⟩ := l _ hi
  rw [←(u _ _ _ _ _ hi (m.2 _ hi).1 k v (n.2 _ hi).1 p q).2]
  exact p

theorem filterRecords (J : Inclusion N M) (hc : Cantor M c) (localC : Cantor N C)
    (live : Live N C G) (h : Meets N G a') (t : Traceable J G a')
    (dec : ∀ i, N.mem i N.omega → ∃ d, Dense N G d ∧ ∀ p, N.mem p d → Decides N p i) :
    ∃ x y, M.mem x c ∧ M.mem y c ∧ Records J G a' x y := by
  obtain ⟨b,a⟩ := t
  have total (i) (hi : N.mem i N.omega) :
      ∃ p j k, N.mem p G ∧ a' p ∧ N.mem j N.two ∧ N.mem k N.two ∧ Locks N p i j k := by
    obtain ⟨_,d,v⟩ := dec i hi
    obtain ⟨_,hp,ap⟩ := h.dense _ d
    obtain ⟨_,_,hj,hk,l⟩ := v _ hp
    exact ⟨_,_,_,d.1 _ hp,ap,hj,hk,l⟩
  have known (i) (hi : M.mem i M.omega) : ∃ j k, M.mem j M.two ∧ M.mem k M.two ∧
      Along M (J.up G) b i j k := by
    rw [←J.omega] at hi
    obtain ⟨_,e,rfl⟩ := (J.members _ _).mp hi
    obtain ⟨_,_,_,hp,ap,j,k,m⟩ := total _ e
    exact ⟨_,_,twoUp J ▸ J.mem.mpr j,twoUp J ▸ J.mem.mpr k,(alongIff a).mpr ⟨_,hp,ap,m⟩⟩
  have unique {i j k v w} (p : Hit N G a' (fun b => Locks N b i j k))
      (q : Hit N G a' (fun b => Locks N b i v w)) : j = v ∧ k = w := by
    obtain ⟨_,hp,l,b⟩ := p
    obtain ⟨_,hq,m,d⟩ := q
    obtain ⟨_,r,_,s,t⟩ := h.joint hp hq l m
    exact liveAt localC live b d ⟨_,r,s,t⟩
  have inv (i j k) (hi : M.mem i M.omega) (hj : M.mem j M.two) (hk : M.mem k M.two)
      (p : Along M (J.up G) b i j k) : ∃ I K L, J.up I = i ∧ J.up K = j ∧ J.up L = k ∧
        Hit N G a' (fun b => Locks N b I K L) := by
    rw [←J.omega] at hi
    rw [←twoUp J] at hj hk
    obtain ⟨_,_,rfl⟩ := (J.members _ _).mp hi
    obtain ⟨_,_,rfl⟩ := (J.members _ _).mp hj
    obtain ⟨_,_,rfl⟩ := (J.members _ _).mp hk
    exact ⟨_,_,_,rfl,rfl,rfl,(alongIff a).mp p⟩
  obtain ⟨x,y,m,n,l⟩ := coordinateFunctions known (by
    intro i j k v w hi hj hk hv hw p q
    obtain ⟨_,_,_,rfl,rfl,rfl,b⟩ := inv _ _ _ hi hj hk p
    obtain ⟨_,_,_,e,rfl,rfl,d⟩ := inv _ _ _ hi hv hw q
    obtain rfl := J.injective e
    obtain ⟨rfl,rfl⟩ := unique b d
    exact ⟨rfl,rfl⟩)
  refine ⟨_,_,(hc _).mpr m,(hc _).mpr n,total,?_⟩
  intro p i j k hp ap hi lock
  have b : M.mem (J.up i) M.omega := J.omega ▸ J.mem.mpr hi
  obtain ⟨_,_,_,e,e1,e2,d⟩ := inv _ _ _ b (m.2 _ b).1 (n.2 _ b).1 (l _ b)
  obtain rfl := J.injective e
  obtain ⟨rfl,rfl⟩ := unique d ⟨_,hp,ap,lock⟩
  rw [e1,e2]
  exact ⟨(m.2 _ b).2,(n.2 _ b).2⟩

end IU611.Fusion
