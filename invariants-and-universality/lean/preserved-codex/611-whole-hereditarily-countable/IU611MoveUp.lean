import IU611DenseSchedule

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

def Pass (M : Sets.{u}) (n p q : M.obj) :=
  ∀ h, M.mem h q → ∃ f g, M.mem f p ∧ M.mem g p ∧
    ∀ i, M.sub i n → (∀ x, M.atPair f i x → M.atPair h i x) ∧
      ∀ x, M.atPair g i x → M.atPair h (adjoin M n i) x

theorem addedUp (J : Inclusion N M) (n i : N.obj) :
    J.up (adjoin N n i) = adjoin M (J.up n) (J.up i) := by
  apply z.ext
  intro x
  rw [adjoinH,J.members]
  constructor
  · rintro ⟨_,k,rfl⟩
    exact (adjoinH.mp k).imp (fun e => J.mem.mpr e) (fun e => congrArg J.up e)
  rintro (k|rfl)
  · obtain ⟨_,i,rfl⟩ := (J.members _ _).mp k
    exact ⟨_,adjoinH.mpr (.inl i),rfl⟩
  exact ⟨_,adjoinH.mpr (.inr rfl),rfl⟩

def FullAt (J : Inclusion N M) (n : N.obj) :=
  ∀ i, M.sub i (J.up n) → ∃ x, N.sub x n ∧ J.up x = i

theorem fullLocal (ha : M.isTrans a) {I : (model ha).obj} (hi : (model ha).mem I (model ha).omega) :
    FullAt (inc ha) I := by
  haveI Z : ZF (model ha) := modelZF ha
  intro i h
  have e := (z.power_spec ..).mpr h
  rw [←fullBits ha hi] at e
  obtain ⟨_,k,rfl⟩ := ((inc ha).members _ _).mp e
  exact ⟨_,(Z.power_spec ..).mp k,rfl⟩

theorem nextUp (h : Next N I P Q) (k : FullAt J I) :
    Pass M (J.up I) (J.up P) (J.up Q) := by
  intro t ht
  obtain ⟨_,a,rfl⟩ := (J.members _ _).mp ht
  obtain ⟨f,g,u,v,m⟩ := h _ a
  refine ⟨_,_,J.mem.mpr u,J.mem.mpr v,?_⟩
  intro i hi
  obtain ⟨i,_,rfl⟩ := k _ hi
  constructor
  · intro x e
    obtain ⟨_,rfl,t⟩ := edgeSource J f i e
    exact J.edge.mpr (m.read.mpr (.inl t))
  intro x e
  obtain ⟨_,rfl,t⟩ := edgeSource J g i e
  rw [←addedUp]
  exact J.edge.mpr (m.read.mpr (.inr ⟨_,t,addsIff.mpr rfl⟩))

theorem crossesUp (h : Crosses N I P D) (k : FullAt J I) :
    Crosses M (J.up I) (J.up P) (J.up D) := by
  intro i j hi hj
  obtain ⟨i,u,rfl⟩ := k _ hi
  obtain ⟨j,v,rfl⟩ := k _ hj
  obtain ⟨_,l,b⟩ := h _ _ u v
  refine ⟨_,J.mem.mpr l,?_⟩
  intro f g x y hf hg fx gy
  obtain ⟨f,ef,rfl⟩ := (J.members _ _).mp hf
  obtain ⟨g,eg,rfl⟩ := (J.members _ _).mp hg
  rw [←addedUp] at gy
  obtain ⟨_,rfl,t⟩ := edgeSource J f i fx
  obtain ⟨_,rfl,w⟩ := edgeSource J g _ gy
  exact J.edge.mpr (b _ _ _ _ ef eg t w)

theorem jointUp (h : JointHit N I P D) (k : FullAt J I) :
    JointHit M (J.up I) (J.up P) (J.up D) := by
  intro i j hi hj
  obtain ⟨i,u,rfl⟩ := k _ hi
  obtain ⟨j,v,rfl⟩ := k _ hj
  obtain ⟨_,l,b⟩ := h _ _ u v
  refine ⟨_,J.mem.mpr l,?_⟩
  intro f x y hf fx fy
  obtain ⟨f,ef,rfl⟩ := (J.members _ _).mp hf
  obtain ⟨_,rfl,t⟩ := edgeSource J f i fx
  obtain ⟨_,rfl,w⟩ := edgeSource J f j fy
  exact J.edge.mpr (b _ _ _ ef t w)

theorem addedEdgeD {n i f x : α → M.obj} (hn : E.V n) (hi : E.V i) (hf : E.V f) (hx : E.V x) :
    L.D E (fun a => M.atPair (f a) (adjoin M (n a) (i a)) (x a)) := by
  apply L.D.congr (P:=fun a => ∃ j, Adds M (n a) (i a) j ∧ M.atPair (f a) j (x a))
  · unfold Adds;repeat' foStep
  exact fun _ => ⟨fun ⟨_,e,u⟩ => addsIff.mp e ▸ u,fun u => ⟨_,addsIff.mpr rfl,u⟩⟩

end IU611.Fusion
