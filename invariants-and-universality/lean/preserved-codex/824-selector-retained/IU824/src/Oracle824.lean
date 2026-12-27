import Registers824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
open IU16410
namespace Brief824
universe u v
variable {N : Sets.{u}} {M : Sets.{v}}
namespace Oracle
def tables (M : Sets.{u}) (l op reg yes no : M.obj) : Prop :=
  nat M l ∧ M.Map op l M.omega ∧ M.Map reg l M.omega ∧
    M.Map yes l M.omega ∧ M.Map no l M.omega
def trace (M : Sets.{u}) (x y l op reg yes no n h pc R : M.obj) : Prop :=
  (∀ i, M.mem i (M.succ h) → M.Map (M.app R i) M.omega M.omega) ∧
  M.app pc M.empty = M.empty ∧ M.app (M.app R M.empty) M.empty = n ∧
  (∀ a, nat M a → a ≠ M.empty → M.app (M.app R M.empty) a = M.empty) ∧
  (∀ i, M.mem i h → M.mem (M.app pc i) l ∧
    step M y op reg yes no (M.app pc i) (M.app R i)
      (M.app pc (M.succ i)) (M.app R (M.succ i))) ∧
  ¬ M.mem (M.app pc h) l ∧ M.app (M.app R h) M.empty = M.app x n

theorem step_valid (j : Inner N M) {l op reg yes no y i k s t : N.obj}
    (hy : real N y) (h : tables N l op reg yes no) (hi : N.mem i l)
    (hs : regVec N s) (ht : regVec N t) :
    step M (j.i y) (j.i op) (j.i reg) (j.i yes) (j.i no) (j.i i) (j.i s) (j.i k) (j.i t) ↔
    step N y op reg yes no i s k t := by
  obtain ⟨_,mop,mreg,myes,mno⟩ := h
  have a := (mreg.2 _ hi).1
  have v := (hs.2 _ a).1
  have unchanged :
      (∀ d, nat M d → d ≠ j.i (N.app reg i) → M.app (j.i t) d = M.app (j.i s) d) ↔
      (∀ d, nat N d → d ≠ N.app reg i → N.app t d = N.app s d) := by
    constructor
    · intro U d hd ne
      have f := U _ ((j.nat_iff d).mpr hd) (fun e => ne (j.inj e))
      rwa [j.app ht hd,j.app hs hd,j.eq_iff] at f
    · intro U d hd ne
      obtain ⟨c,hc,rfl⟩ := j.nat_back hd
      rw [j.app ht hc,j.app hs hc,U _ hc (fun e => ne (congrArg _ e))]
  unfold step
  simp only [j.app mop hi,j.app mreg hi,j.app myes hi,j.app mno hi,
    j.app hs a,j.app ht a,j.app hy v,unchanged,← j.succ,← j.empty,← j.one,← j.two,j.eq_iff,j.mem]

theorem trace_valid (j : Inner N M) {x y l op reg yes no n h pc R B : N.obj}
    (hx : real N x) (hy : real N y) (pr : tables N l op reg yes no) (hn : nat N n)
    (hh : nat N h) (mp : N.Map pc (N.succ h) N.omega) (mr : N.Map R (N.succ h) B) :
    trace M (j.i x) (j.i y) (j.i l) (j.i op) (j.i reg) (j.i yes) (j.i no)
      (j.i n) (j.i h) (j.i pc) (j.i R) ↔
    trace N x y l op reg yes no n h pc R := by
  have rows :
      (∀ i, M.mem i (M.succ (j.i h)) → regVec M (M.app (j.i R) i)) ↔
      (∀ i, N.mem i (N.succ h) → regVec N (N.app R i)) := by
    rw [← j.succ]
    constructor
    · intro U i hi
      have t := U _ ((j.mem ..).mpr hi)
      rwa [j.app mr hi,j.regVec_iff] at t
    · intro U i hi
      obtain ⟨a,ha,rfl⟩ := j.unpack hi
      rw [j.app mr ha,j.regVec_iff]
      exact U _ ha
  unfold trace
  unfold regVec at rows
  rw [rows]
  apply and_congr_right
  intro vec
  have z := j.inside.zero_nat
  have ze := j.inside.zero_le hh
  have last := (j.inside.succ_iff h h).mpr (.inl rfl)
  have vz := vec _ ze
  have vh := vec _ last
  have tail :
      (∀ a, nat M a → a ≠ M.empty → M.app (M.app (j.i R) M.empty) a = M.empty) ↔
      (∀ a, nat N a → a ≠ N.empty → N.app (N.app R N.empty) a = N.empty) := by
    rw [← j.empty,j.app mr ze]
    constructor
    · intro U a ha na
      have u := U _ ((j.nat_iff _).mpr ha) (fun e => na (j.inj e))
      rwa [j.app vz ha,j.eq_iff] at u
    · intro U a ha na
      obtain ⟨b,hb,rfl⟩ := j.nat_back ha
      rw [j.app vz hb,U b hb (fun e => na (congrArg _ e))]
  have transition :
      (∀ i, M.mem i (j.i h) → M.mem (M.app (j.i pc) i) (j.i l) ∧
        step M (j.i y) (j.i op) (j.i reg) (j.i yes) (j.i no)
          (M.app (j.i pc) i) (M.app (j.i R) i)
          (M.app (j.i pc) (M.succ i)) (M.app (j.i R) (M.succ i))) ↔
      (∀ i, N.mem i h → N.mem (N.app pc i) l ∧
        step N y op reg yes no (N.app pc i) (N.app R i)
          (N.app pc (N.succ i)) (N.app R (N.succ i))) := by
    have one : ∀ i, N.mem i h → (
        (M.mem (M.app (j.i pc) (j.i i)) (j.i l) ∧
          step M (j.i y) (j.i op) (j.i reg) (j.i yes) (j.i no)
            (M.app (j.i pc) (j.i i)) (M.app (j.i R) (j.i i))
            (M.app (j.i pc) (M.succ (j.i i))) (M.app (j.i R) (M.succ (j.i i)))) ↔
        (N.mem (N.app pc i) l ∧
          step N y op reg yes no (N.app pc i) (N.app R i)
            (N.app pc (N.succ i)) (N.app R (N.succ i)))) := by
      intro i hi
      have is := (j.inside.succ_iff h i).mpr (.inr hi)
      have si := (j.inside.step_le hh (j.inside.lt_nat hh hi)).mpr hi
      rw [← j.succ,j.app mp is,j.mem,j.app mr is,j.app mp si,j.app mr si]
      exact and_congr_right fun il => step_valid j hy pr il (vec i is) (vec _ si)
    constructor
    · exact fun u i hi => (one i hi).mp (u _ ((j.mem ..).mpr hi))
    · intro u i hi
      obtain ⟨a,ha,rfl⟩ := j.unpack hi
      exact (one a ha).mpr (u a ha)
  rw [tail,transition,← j.empty,j.app mp ze,j.eq_iff,j.app mr ze,j.app vz z,j.eq_iff,
    j.app mp last,j.mem,j.app mr last,j.app vh z,j.app hx hn,j.eq_iff]

end Oracle
end Brief824

namespace Brief824.Inner
open Oracle IU16410
universe u v
variable {N : Sets.{u}} {M : Sets.{v}} (j : Inner N M)
theorem natmap {g n : N.obj} (m : N.Map g n N.omega) :
    M.Map (j.i g) (j.i n) M.omega := by
  rw [← j.omega,j.map_iff]
  exact m

theorem old_table {g : M.obj} {n : N.obj} (hn : nat N n)
    (m : M.Map g (j.i n) M.omega) :
    ∃ f, N.Map f n N.omega ∧ j.i f = g := by
  rw [← j.omega] at m
  obtain ⟨f,rfl⟩ := j.finite_graph ((j.nat_iff ..).mpr hn) m
  exact ⟨f,(j.map_iff ..).mp m,rfl⟩

/-- The actual indexed oracle program test in Candidate is absolute, including
the entire internal computation history in the downward direction. -/
theorem tle_iff {x y : N.obj} (hx : real N x) (hy : real N y) :
    tle M (j.i x) (j.i y) ↔ tle N x y := by
  constructor
  · rintro ⟨l,op,reg,yes,no,hl,mop,mreg,myes,mno,compute⟩
    obtain ⟨L,hL,rfl⟩ := j.nat_back hl
    obtain ⟨o,mo,rfl⟩ := j.old_table hL mop
    obtain ⟨r,mr,rfl⟩ := j.old_table hL mreg
    obtain ⟨b,mb,rfl⟩ := j.old_table hL myes
    obtain ⟨c,mc,rfl⟩ := j.old_table hL mno
    have pr : tables N L o r b c := ⟨hL,mo,mr,mb,mc⟩
    refine ⟨L,o,r,b,c,hL,mo,mr,mb,mc,?_⟩
    intro n hn
    obtain ⟨h,pc,R,B,hh,mp,mR,tr⟩ := compute _ ((j.nat_iff ..).mpr hn)
    have rows := tr.1
    have init := j.init (rows _ (j.outside.zero_le hh)) tr.2.2.2.1
    have inc : ∀ i, M.mem i h → M.mem (M.app R i) (j.i (vectors N)) →
        M.mem (M.app R (M.succ i)) (j.i (vectors N)) := by
      intro i ih old
      obtain ⟨il,step'⟩ := tr.2.2.2.2.1 i ih
      have si := (j.outside.step_le hh (j.outside.lt_nat hh ih)).mpr ih
      exact j.after_step old (rows i ((j.outside.succ_iff ..).mpr (.inr ih)))
        (rows _ si) mreg il step'
    obtain ⟨U,rfl,mu⟩ := j.history hh mR init inc
    obtain ⟨H,hH,rfl⟩ := j.nat_back hh
    rw [← j.succ] at mp mu
    obtain ⟨P,mP,rfl⟩ := j.old_table (j.inside.succ_nat hH) mp
    have mU := (j.map_iff ..).mp mu
    exact ⟨H,P,U,vectors N,hH,mP,mU,(trace_valid j hx hy pr hn hH mP mU).mp tr⟩
  · rintro ⟨l,op,reg,yes,no,hl,mop,mreg,myes,mno,compute⟩
    have pr : tables N l op reg yes no := ⟨hl,mop,mreg,myes,mno⟩
    refine ⟨_,_,_,_,_,(j.nat_iff ..).mpr hl,j.natmap mop,j.natmap mreg,
      j.natmap myes,j.natmap mno,?_⟩
    intro n hn
    obtain ⟨k,hk,rfl⟩ := j.nat_back hn
    obtain ⟨h,pc,R,B,hh,mp,mR,tr⟩ := compute k hk
    have mp' := j.natmap mp
    have mR' := (j.map_iff ..).mpr mR
    rw [j.succ] at mp' mR'
    exact ⟨_,_,_,_,(j.nat_iff ..).mpr hh,mp',mR',(trace_valid j hx hy pr hk hh mp mR).mpr tr⟩
end Brief824.Inner
