import Limit824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
open IU16410
namespace Brief824.Approx
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M) {W d b : M.obj} {D : System M}
include h

theorem limit (md : regVec M d) (mb : regVec M b) (a : chain D W d b) :
    ∃ V, M.sub V M.omega ∧ ∀ k, nat M k → ∀ i, M.mem i (M.app d k) →
      (M.mem i V ↔ M.atPair W (M.app b k) i) := by
  let q := someQ (someQ (someQ
    (both (cell 4 2 1) (both (cell 5 2 0) (both (.mem 3 1) (cell 6 0 3))))))
  obtain ⟨V,e⟩ := h.separation q (push d (push b fun _ => W)) M.omega
  refine ⟨V,fun _ v => ((e _).mp v).1,?_⟩
  intro k nk i ik
  rw [e]
  simp only [q,some_ok,both_ok,cell_ok _ h,mem_ok,push]
  constructor
  · rintro ⟨_,l,m,u,lm,lu,im,t⟩
    obtain ⟨nl,eq⟩ := h.fmap md lm
    rw [← eq] at im
    rw [← (h.fmap mb lu).2] at t
    rcases h.omega_ord.2.2 _ _ nk nl with rfl|kl|lk
    · exact t
    · exact (later h md mb a ik _ nl kl).2.mp t
    · exact (later h md mb a im _ nk lk).2.mpr t
  · exact fun t => ⟨h.lt_nat (md.2 _ nk).1 ik,k,_,_,(md.2 _ nk).2,(mb.2 _ nk).2,ik,t⟩

theorem together (md : regVec M d) (a : chain D W d b)
    {i j : M.obj} (ni : nat M i) (nj : nat M j) :
    ∃ k, nat M k ∧ M.mem i (M.app d k) ∧ M.mem j (M.app d (M.succ k)) := by
  obtain ⟨m,nm,im,jm⟩ := enlarge h ni nj
  have v := high h md a m nm
  have nm' := h.succ_nat nm
  have u := (md.2 _ nm').1
  exact ⟨_,nm',Address.lt_trans h u im v,
    Address.lt_trans h (md.2 _ (h.succ_nat nm')).1 (Address.lt_trans h u jm v) (a _ nm').1⟩

theorem sat_of_path {E : M.obj} (e : presents D W E)
    (p : Path.branch M M.omega E) : ∃ V, sat D V := by
  obtain ⟨f,mf,t⟩ := p
  obtain ⟨d,b,md,mb,r⟩ := h.unzip mf
  have a : chain D W d b :=
    fun k nk => (e _ _ _ _ _ _ (r k nk) (r _ (h.succ_nat nk))).mp (t k nk)
  obtain ⟨V,sub,v⟩ := limit h md mb a
  refine ⟨V,sub,?_⟩
  intro i ni
  obtain ⟨k,nk,ik,ik'⟩ := together h md a ni ni
  obtain ⟨_,y,n,_,g⟩ := (a k nk).2 _ ik
  have ei := v _ (h.succ_nat nk) _ ik'
  refine ⟨fun u => ei.mpr (y u),fun u m => n u (ei.mp m),?_,?_⟩
  · intro j nj ij
    obtain ⟨l,nl,il,jl⟩ := together h md a ni nj
    have il' := Address.lt_trans h (md.2 _ (h.succ_nat nl)).1 il (a _ nl).1
    rw [v _ (h.succ_nat nl) _ il',v _ (h.succ_nat nl) _ jl]
    exact ((a _ nl).2 _ il).2.2.2.1 _ jl ij
  intro gate
  constructor
  · intro iv j nj ij jv
    obtain ⟨l,nl,il,jl⟩ := together h md a ni nj
    have il' := Address.lt_trans h (md.2 _ (h.succ_nat nl)).1 il (a _ nl).1
    exact (((a _ nl).2 _ il).2.2.2.2 gate).mp ((v _ (h.succ_nat nl) _ il').mp iv)
      j jl ij ((v _ (h.succ_nat nl) _ jl).mp jv)
  · intro no
    apply ei.mpr
    apply (g gate).mpr
    intro j jm ij t'
    exact no j (h.lt_nat (md.2 _ (h.succ_nat nk)).1 jm) ij
      ((v _ (h.succ_nat nk) _ jm).mpr t')

theorem projection {W E p : M.obj} (w : works M W) (e : presents D W E)
    (rp : real M p) (r : records M p E) :
    (∃ x, Tree.projection M p x) ↔ ∃ V, sat D V := by
  rw [Tree.projects_iff h rp r]
  exact ⟨sat_of_path h e,fun ⟨_,s⟩ => path_of_sat h w e s⟩
end Brief824.Approx
