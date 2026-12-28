import IU4101GroundRoster
import IU4101InternalRectangleName
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101CodedForce.Ground
open IU4102 IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

/-- A bit has a positive observation densely below this condition. -/
def Yes (P G T x b p : V) : Prop :=
  p ∈ P ∧ ∀ r : V, Cone P G p r → ∃ t : V, Cone P G r t ∧ rel T x b t

def No (P G T x b p : V) : Prop :=
  p ∈ P ∧ ∀ r : V, Cone P G p r → ¬ rel T x b r

def yesF (P G T x b p : Nat) : IU4102.F :=
  both (.mem p P) (.all (.imp (coneF (P+1) (G+1) (p+1) 0)
    (ex (both (coneF (P+2) (G+2) 1 0) (relF (T+2) (x+2) (b+2) 0)))))

def noF (P G T x b p : Nat) : IU4102.F :=
  both (.mem p P) (.all (.imp (coneF (P+1) (G+1) (p+1) 0)
    (.imp (relF (T+1) (x+1) (b+1) 0) .bot)))

theorem yesS (s : Nat → V) (P G T x b p : Nat) :
    sat (yesF P G T x b p) s ↔ Yes (s P) (s G) (s T) (s x) (s b) (s p) := by
  simp only [yesF,Yes,andS,exS,coneS,relS,sat,push]

theorem noS (s : Nat → V) (P G T x b p : Nat) :
    sat (noF P G T x b p) s ↔ No (s P) (s G) (s T) (s x) (s b) (s p) := by
  simp only [noF,No,andS,coneS,relS,sat,push]

variable {P G T x b p q : V}

theorem Yes.down (hp : Yes P G T x b p) (fp : Frame P G) (pq : Cone P G p q) :
    Yes P G T x b q :=
  ⟨pq.1,fun r qr => hp.2 r (pq.trans qr fp hp.1)⟩

theorem No.down (hp : No P G T x b p) (fp : Frame P G) (pq : Cone P G p q) :
    No P G T x b q :=
  ⟨pq.1,fun r qr => hp.2 r (pq.trans qr fp hp.1)⟩

def PositiveDown (P G T : V) : Prop :=
  ∀ x b p q : V, p ∈ P → Cone P G p q → rel T x b p → rel T x b q

theorem rows (H : ZF V) (w x : V) (fp : Frame P G) (dn : PositiveDown P G T) :
    ∃ R N : V, RowsRegular P G w R ∧ RowsNeg P G w R N ∧
      ∀ b : V, b ∈ w → ∀ r : V,
        (val R b r ↔ Yes P G T x b r) ∧ (val N b r ↔ No P G T x b r) := by
  obtain ⟨R,hR⟩ := truth_relation H w P (Yes P G T x) (yesF 4 5 6 7 1 0)
    (push G (push T fun _ => x)) (by intros; simp only [yesS,push])
  obtain ⟨N,hN⟩ := truth_relation H w P (No P G T x) (noF 4 5 6 7 1 0)
    (push G (push T fun _ => x)) (by intros; simp only [noS,push])
  have read (b : V) (bw : b ∈ w) (r : V) :
      (val R b r ↔ Yes P G T x b r) ∧ (val N b r ↔ No P G T x b r) :=
    ⟨(hR b r).trans ⟨fun h => h.2.2,fun h => ⟨bw,h.1,h⟩⟩,
     (hN b r).trans ⟨fun h => h.2.2,fun h => ⟨bw,h.1,h⟩⟩⟩
  have hit (b r : V) (bw : b ∈ w) (rp : r ∈ P) (h : rel T x b r) : val R b r :=
    (read b bw r).1.mpr ⟨rp,fun s rs =>
      ⟨s,Cone.top fp rs.1,dn x b r s rp rs h⟩⟩
  refine ⟨R,N,?_,?_,read⟩
  · intro b bw p
    refine (read b bw p).1.trans ⟨fun h =>
      ⟨h.1,fun r rp pr => ⟨r,rp,fp.1 r rp,(read b bw r).1.mpr (h.down fp ⟨rp,pr⟩)⟩⟩,?_⟩
    rintro ⟨pp,ev⟩
    refine ⟨pp,fun r pr => ?_⟩
    obtain ⟨s,sp,rs,vs⟩ := ev r pr.1 pr.2
    obtain ⟨t,st,vt⟩ := ((read b bw s).1.mp vs).2 s (Cone.top fp sp)
    exact ⟨t,Cone.trans ⟨sp,rs⟩ st fp pr.1,vt⟩
  · intro b bw p
    refine (read b bw p).2.trans ⟨?_,fun h =>
      ⟨h.1,fun r pr v => h.2 r pr.1 pr.2 (hit b r bw pr.1 v)⟩⟩
    intro h
    refine ⟨h.1,fun r rp pr v => ?_⟩
    obtain ⟨s,rs,vs⟩ := ((read b bw r).1.mp v).2 r (Cone.top fp rp)
    exact h.2 s (Cone.trans ⟨rp,pr⟩ rs fp h.1) vs

def Leaf (P G w T x p d : V) : Prop :=
  p ∈ P ∧ sub d w ∧ ∀ b : V, b ∈ w →
    (Yes P G T x b p ↔ b ∈ d) ∧ (No P G T x b p ↔ b ∉ d)

def leafF (P G w T x p d : Nat) : IU4102.F :=
  both (.mem p P) (both (subF d w) (.all (.imp (.mem 0 (w+1)) (both
    (iffF (yesF (P+1) (G+1) (T+1) (x+1) 0 (p+1)) (.mem 0 (d+1)))
    (iffF (noF (P+1) (G+1) (T+1) (x+1) 0 (p+1)) (.imp (.mem 0 (d+1)) .bot))))))

theorem leafS (s : Nat → V) (P G w T x p d : Nat) :
    sat (leafF P G w T x p d) s ↔ Leaf (s P) (s G) (s w) (s T) (s x) (s p) (s d) := by
  simp only [leafF,Leaf,yesS,noS,andS,subS,iffS,sat,push]

theorem Leaf.down {w d : V} (h : Leaf P G w T x p d)
    (fp : Frame P G) (pq : Cone P G p q) : Leaf P G w T x q d := by
  refine ⟨pq.1,h.2.1,fun b bw => ?_⟩
  have pos (bd : b ∈ d) := ((h.2.2 b bw).1.mpr bd).down fp pq
  have neg (bd : b ∉ d) := ((h.2.2 b bw).2.mpr bd).down fp pq
  have clash (y : Yes P G T x b q) (n : No P G T x b q) : False := by
    obtain ⟨t,qt,v⟩ := y.2 q (Cone.top fp pq.1)
    exact n.2 t qt v
  exact ⟨⟨fun y => Classical.byContradiction (fun nb => clash y (neg nb)),pos⟩,
    ⟨fun n bd => clash (pos bd) n,neg⟩⟩

theorem Leaf.only (H : ZF V) {w d e : V} (h : Leaf P G w T x p d)
    (k : Leaf P G w T x q e) (fp : Frame P G) (pq : Cone P G p q) : d = e := by
  have h' := h.down fp pq
  exact ext H fun b => ⟨fun bd =>
    (k.2.2 b (h.2.1 b bd)).1.mp ((h'.2.2 b (h.2.1 b bd)).1.mpr bd),
    fun be => (h'.2.2 b (k.2.1 b be)).1.mp ((k.2.2 b (k.2.1 b be)).1.mpr be)⟩

def EqualBits (P G Q J w T U x y p q : V) : Prop :=
  ∀ b r s : V, b ∈ w → Cone P G p r → Cone Q J q s →
    (rel T x b r → No Q J U y b s → False) ∧ (No P G T x b r → rel U y b s → False)

theorem paired_bits (H : ZF V) {Q J w U y : V} (fp : Frame P G) (fq : Frame Q J)
    (dp : PositiveDown P G T) (dq : PositiveDown Q J U) (hp : p ∈ P) (hq : q ∈ Q) :
    EqualBits P G Q J w T U x y p q ↔ ∃ d : V, Leaf P G w T x p d ∧ Leaf Q J w U y q d := by
  constructor
  · intro eq
    obtain ⟨R,N,rR,nR,left⟩ := rows H w x fp dp
    obtain ⟨S,M,rS,nS,right⟩ := rows H w y fq dq
    have cross : ∀ b r s : V, b ∈ w → Below G r p → Below J s q →
        (val R b r → val M b s → False) ∧ (val N b r → val S b s → False) := by
      intro b r s bw pr qs
      constructor
      · intro v u
        have hr := (left b bw r).1.mp v
        have hs := (right b bw s).2.mp u
        obtain ⟨t,rt,vt⟩ := hr.2 r (Cone.top fp hr.1)
        exact (eq b t s bw (Cone.trans ⟨hr.1,pr⟩ rt fp hp) ⟨hs.1,qs⟩).1 vt hs
      · intro v u
        have hr := (left b bw r).2.mp v
        have hs := (right b bw s).1.mp u
        obtain ⟨t,st,vt⟩ := hs.2 s (Cone.top fq hs.1)
        exact (eq b r t bw ⟨hr.1,pr⟩ (Cone.trans ⟨hs.1,qs⟩ st fq hq)).2 hr vt
    obtain ⟨d,sub',a⟩ := cross_rectangle_ground_name H fp fq hp hq rR rS nR nS cross
    refine ⟨d,⟨hp,sub',fun b bw => ?_⟩,⟨hq,sub',fun b bw => ?_⟩⟩
    · have t := (a b bw).1 p hp (fp.1 p hp)
      exact ⟨(left b bw p).1.symm.trans t.1,(left b bw p).2.symm.trans t.2⟩
    · have t := (a b bw).2 q hq (fq.1 q hq)
      exact ⟨(right b bw q).1.symm.trans t.1,(right b bw q).2.symm.trans t.2⟩
  · rintro ⟨d,a,b⟩ k kw' s kw r' s'
    have l := (a.down fp r').2.2 k kw
    have r := (b.down fq s').2.2 k kw
    exact ⟨fun h n => r.2.mp n (l.1.mp ⟨r'.1, fun t ct =>
      ⟨t,Cone.top fp ct.1,dp x k kw' t r'.1 ct h⟩⟩),fun n h =>
      l.2.mp n (r.1.mp ⟨s'.1, fun t ct => ⟨t,Cone.top fq ct.1,dq y k s t s'.1 ct h⟩⟩)⟩
end IU4101CodedForce.Ground
