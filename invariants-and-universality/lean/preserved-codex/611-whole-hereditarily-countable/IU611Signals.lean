import IU611Prefix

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

def Same (M : Sets.{u}) (o : Bool) (f g : M.obj) := if o then f = g else f = f

def Seen (M : Sets.{u}) (o : Bool) (h x y n a b : M.obj) :=
  ∃ i j p f g, Prefix M x n i ∧ Prefix M y n j ∧ M.atPair h n p ∧
    M.mem f p ∧ M.mem g p ∧ Same M o f g ∧ M.atPair f i a ∧ M.atPair g j b

def Bounds (M : Sets.{u}) (o : Bool) (h x y n w : M.obj) :=
  ∀ a b, Seen M o h x y n a b → M.atPair w a b

variable {o : Bool}

omit z in
theorem sameD {f g : α → M.obj} (hf : E.V f) (hg : E.V g) :
    L.D E (fun i => Same M o (f i) (g i)) := by
  cases o
  · exact L.D.eq hf hf
  exact L.D.eq hf hg

theorem boundsD {h x y n w : α → M.obj} (hh : E.V h) (hx : E.V x) (hy : E.V y)
    (hn : E.V n) (hw : E.V w) : L.D E (fun i => Bounds M o (h i) (x i) (y i) (n i) (w i)) := by
  unfold Bounds Seen Prefix; repeat' first | apply sameD | foStep

theorem seenIff (seq : Sequence J R A U h d e) (hn : M.mem n M.omega)
    (hi : Prefix M x n i) (hj : Prefix M y n j) :
    Seen M o h x y n a b ↔ ∃ f g, M.mem f (M.app h n) ∧ M.mem g (M.app h n) ∧
      Same M o f g ∧ M.atPair f i a ∧ M.atPair g j b := by
  constructor
  · rintro ⟨i',j',p,f,g,u,v,l,k⟩
    rw [u.unique hi,v.unique hj,(val seq.graph l).2] at k
    exact ⟨f,g,k⟩
  rintro ⟨f,g,k⟩
  exact ⟨i,j,_,f,g,hi,hj,seq.graph.2 _ hn,k⟩

def PredRow (M : Sets.{u}) (x n f g : M.obj) :=
  ∀ i j a, Prefix M x n i → Prefix M x (M.succ n) j → M.atPair f j a → M.atPair g i a

theorem predRows (seq : Sequence J R A U h d e)
    (full : ∀ i, N.mem i N.omega → FullAt J i) (hn : M.mem n M.omega)
    (hf : M.mem f (M.app h (M.succ n))) (x : M.obj) :
    ∃ g, M.mem g (M.app h n) ∧ ∀ y, (M.atPair x n M.one ↔ M.atPair y n M.one) →
      PredRow M y n f g := by
  obtain ⟨g,k,hg,hk,t⟩ := seq.pass _ hn _ hf
  have w := graph (seq.row full (z.infinity.1.2 _ hn) hf)
  by_cases q : M.atPair x n M.one
  · refine ⟨k,hk,?_⟩
    intro y u i j a vi vj b
    rw [vj.unique (vi.one (u.mp q))] at b
    have m := ((seq.row full hn hk).2 _ ((z.power_spec ..).mpr vi.sub)).2
    rw [(val w b).2,←(val w ((t _ vi.sub).2 _ m)).2]
    exact m
  refine ⟨g,hg,?_⟩
  intro y u i j a vi vj b
  rw [vj.unique (vi.zero (mt u.mpr q))] at b
  have m := ((seq.row full hn hg).2 _ ((z.power_spec ..).mpr vi.sub)).2
  rw [(val w b).2,←(val w ((t _ vi.sub).1 _ m)).2]
  exact m

end IU611.Fusion
