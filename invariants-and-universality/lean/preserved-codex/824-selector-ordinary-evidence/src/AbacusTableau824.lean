import AbacusStore824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
open IU16410
namespace Brief824.Abacus
universe u
variable {M : Sets.{u}} (h : ZF M)
include h
open Syntax

theorem write_all {I R B : M.obj} (mr : M.Map R I B)
    (rows : ∀ i, M.mem i I → regVec M (M.app R i)) :
    ∃ T, M.Map T I (vectors M) ∧ ∀ i, M.mem i I →
      pure M (M.app T i) ∧ mirrors M (M.app T i) (M.app R i) := by
  let P := fun i D => pure M D ∧ mirrors M D (M.app R i)
  let q := both (F.pureF 3 0) (someQ (both (cell 5 3 0) (F.mir 4 1 0)))
  let s := push M.omega (fun _ => R)
  refine h.tabulate P q s ?_ ?_
  · intro i hi D z
    unfold q
    rw [both_ok,F.pure_ok h _ _ _ rfl,some_ok]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨v,t⟩
      rw [both_ok,cell_ok _ h] at t
      have e : M.app R i = v := (h.fmap mr t.1).2
      subst v
      exact (F.mir_ok h _ _ _ _ rfl (rows _ hi)).mp t.2
    · intro e
      refine ⟨M.app R i,(both_ok ..).mpr ⟨(cell_ok _ h ..).mpr (mr.2 i hi).2,?_⟩⟩
      exact (F.mir_ok h _ _ _ _ rfl (rows _ hi)).mpr e
  · intro i hi
    obtain ⟨D,p,d,m⟩ := build h (rows i hi)
    exact ⟨D,p,⟨d,m⟩,fun _ b => same_store h b.1 d b.2 m⟩

theorem read_all {I T B : M.obj} (mt : M.Map T I B)
    (rows : ∀ i, M.mem i I → store M (M.app T i)) :
    ∃ R, M.Map R I (vectors M) ∧ ∀ i, M.mem i I →
      regVec M (M.app R i) ∧ mirrors M (M.app T i) (M.app R i) := by
  let P := fun i f => regVec M f ∧ mirrors M (M.app T i) f
  let q := both (mapGraph 0 3 3) (someQ (both (cell 5 3 0) (F.mir 4 0 1)))
  let s := push M.omega (fun _ => T)
  refine h.tabulate P q s ?_ ?_
  · intro i hi f z
    unfold q
    rw [both_ok,mapGraph_ok h,some_ok]
    apply and_congr_right
    intro mf
    constructor
    · rintro ⟨D,t⟩
      rw [both_ok,cell_ok _ h] at t
      have e : M.app T i = D := (h.fmap mt t.1).2
      subst D
      exact (F.mir_ok h (push (M.app T i) (push f (push z (push i s)))) 4 0 1 rfl mf).mp t.2
    · intro e
      refine ⟨M.app T i,(both_ok ..).mpr ⟨(cell_ok _ h ..).mpr (mt.2 i hi).2,?_⟩⟩
      exact (F.mir_ok h (push (M.app T i) (push f (push z (push i s)))) 4 0 1 rfl mf).mpr e
  · intro i hi
    obtain ⟨f,mf,p⟩ := read h (rows i hi)
    have bound : M.mem f (vectors M) := by
      apply (h.power_spec ..).mpr
      intro t ht
      obtain ⟨a,b,na,nb,rfl⟩ := ZF.range_of_map mf ht
      exact h.ordered_in na nb
    exact ⟨f,bound,⟨mf,p⟩,fun _ b => h.graph_ext b.1 mf
      (fun k nk => same_height h (b.2 _ nk) (p _ nk))⟩

def instruction (M : Sets.{u}) (word u a b c : M.obj) :=
  ∃ i j, idx M u a i ∧ idx M b c j ∧ idx M i j word

def compiles (M : Sets.{u}) (l program op reg yes no : M.obj) :=
  ∀ i, M.mem i l → instruction M (M.app program i) (M.app op i) (M.app reg i)
    (M.app yes i) (M.app no i)

theorem deterministic {w u a b c U A B C : M.obj} (e : instruction M w u a b c)
    (f : instruction M w U A B C) : u = U ∧ a = A ∧ b = B ∧ c = C := by
  obtain ⟨i,j,x,y,z⟩ := e
  obtain ⟨I,J,X,Y,Z⟩ := f
  obtain ⟨rfl,rfl⟩ := Address.unique h z Z
  have e' := Address.unique h x X
  exact ⟨e'.1,e'.2,Address.unique h y Y⟩

theorem assemble {l op reg yes no : M.obj} (t : Oracle.tables M l op reg yes no) :
    ∃ program, M.Map program l M.omega ∧ compiles M l program op reg yes no := by
  obtain ⟨_,o,r,y,n⟩ := t
  obtain ⟨f,mf,hf⟩ := h.zip o r
  obtain ⟨g,mg,hg⟩ := h.zip y n
  obtain ⟨p,mp,hp⟩ := h.zip mf mg
  exact ⟨p,mp,fun i hi => ⟨_,_,hf i hi,hg i hi,hp i hi⟩⟩

theorem disassemble {l program : M.obj} (nl : nat M l) (m : M.Map program l M.omega) :
    ∃ op reg yes no, Oracle.tables M l op reg yes no ∧ compiles M l program op reg yes no := by
  obtain ⟨f,g,mf,mg,hp⟩ := h.unzip m
  obtain ⟨o,r,mo,mr,hf⟩ := h.unzip mf
  obtain ⟨y,n,my,mn,hg⟩ := h.unzip mg
  exact ⟨o,r,y,n,⟨nl,mo,mr,my,mn⟩,fun i hi => ⟨_,_,hf i hi,hg i hi,hp i hi⟩⟩
end Brief824.Abacus
