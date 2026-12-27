import IU611BranchFilters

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

def Settled (M : Sets.{u}) (h x i j : M.obj) :=
  ∃ n, M.mem n M.omega ∧ ∀ m, M.mem m M.omega → M.sub n m →
    ∀ p f k a, M.atPair h m p → M.mem f p → Prefix M x m k → M.atPair f k a → M.atPair a i j

def Output (M : Sets.{u}) (h x y : M.obj) :=
  ∀ i, M.mem i M.omega → ∃ j, M.atPair y i j ∧ Settled M h x i j

theorem outputDef (h : M.obj) : DefRel M (Output M h) := by
  apply L.D.binary
  unfold Output Settled Prefix; repeat' foStep

variable {o : Bool}
variable (seq : Sequence J R A U h d e)
    (full : ∀ i, N.mem i N.omega → FullAt J i)
include seq full

omit seq full z in
theorem sameSelf (o : Bool) (f : M.obj) : Same M o f f := by
  cases o <;> exact rfl

theorem recorded (co : o = true → Tail M x y m)
    (r : Records J G (Follow J o h x y m) a b) : Output M h x a ∧ Output M h y b := by
  have all (i) (hi : M.mem i M.omega) : ∃ j k, M.atPair a i j ∧ M.atPair b i k ∧
      Settled M h x i j ∧ Settled M h y i k := by
    rw [←J.omega] at hi
    obtain ⟨i,mi,rfl⟩ := (J.members _ _).mp hi
    obtain ⟨p,j,k,hp,u,_,_,l⟩ := r.total _ mi
    obtain ⟨v,w⟩ := r.sound _ _ _ _ hp u mi l
    obtain ⟨n,hn,s,t⟩ := u
    have tail : o = true → Tail M x y n := fun e _ h a => co e _ h (fun g => a (s _ g))
    have lock {q f u v a b} (hq : M.mem q M.omega) (sub : M.sub n q)
        (hf : M.mem f (M.app h q)) (hu : Prefix M x q u) (hv : Prefix M y q v)
        (i : M.atPair f u a) (j : M.atPair f v b) :=
      lockUp J l _ _ (later seq full hn tail t hq sub _ _
        ((seenIff seq hq hu hv).mpr ⟨_,_,hf,hf,sameSelf _ _,i,j⟩))
    refine ⟨_,_,v,w,⟨_,hn,?_⟩,⟨_,hn,?_⟩⟩
    · intro q hq sub p f k a e hf pk i
      rw [(val seq.graph e).2] at hf
      obtain ⟨v,hv⟩ := prefixExists y q
      exact (lock hq sub hf pk hv i ((seq.row full hq hf).2 _ ((z.power_spec ..).mpr hv.sub)).2).1
    intro q hq sub p f k a e hf pk i
    rw [(val seq.graph e).2] at hf
    obtain ⟨v,hv⟩ := prefixExists x q
    exact (lock hq sub hf hv pk ((seq.row full hq hf).2 _ ((z.power_spec ..).mpr hv.sub)).2 i).2
  constructor
  · intro i hi
    obtain ⟨_,_,l,_,e,_⟩ := all i hi
    exact ⟨_,l,e⟩
  intro i hi
  obtain ⟨_,_,_,l,_,e⟩ := all i hi
  exact ⟨_,l,e⟩

theorem outputUnique (hc : Cantor M c) (inside : M.sub (J.up A) c)
    (ha : M.mem a c) (hb : M.mem b c) (u : Output M h x a) (v : Output M h x b) : a = b := by
  have ga := graph ((hc _).mp ha)
  have gb := graph ((hc _).mp hb)
  apply graphExt ga gb
  intro i hi
  obtain ⟨j,mj,l,ml,t⟩ := u i hi
  obtain ⟨k,mk,d,md,w⟩ := v i hi
  obtain ⟨n,hn,s,q⟩ := maxNat ml md
  have h' := hn
  rw [←J.omega] at h'
  obtain ⟨n,mn,rfl⟩ := (J.members _ _).mp h'
  obtain ⟨p,hp,rp⟩ := seq.levels n mn
  obtain ⟨f,mf,_⟩ := zn.foundation _ hp.1
  have e := J.mem.mpr mf
  rw [rp] at e
  obtain ⟨a,u⟩ := prefixExists x (J.up n)
  have r := (seq.row full hn e).2 _ ((z.power_spec ..).mpr u.sub)
  have g := graph ((hc _).mp (inside _ r.1))
  rw [←(val ga mj).2,←(val gb mk).2,(val g (t _ hn s _ _ _ _ (seq.graph.2 _ hn) e u r.2)).2,
    (val g (w _ hn q _ _ _ _ (seq.graph.2 _ hn) e u r.2)).2]

end IU611.Fusion
