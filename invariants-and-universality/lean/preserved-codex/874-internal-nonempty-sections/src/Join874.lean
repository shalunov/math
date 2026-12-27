import Parity874
open IU16410
set_option autoImplicit false
set_option warningAsError true
universe u
namespace IU874
variable {M : Sets.{u}}

open F
namespace ZF
variable (z : ZF M) {d x y C : M.obj}
include z

def BitSlot (M : Sets.{u}) (d x y a b : M.obj) : Prop :=
  ∃ i, M.mem i M.omega ∧
    ((a = M.app d i ∧ b = M.app x i) ∨
      (a = M.succ (M.app d i) ∧ b = M.app y i))

theorem slot_unique (hd : doubling M d) {a b c : M.obj}
    (h : BitSlot M d x y a b) (g : BitSlot M d x y a c) : b = c := by
  obtain ⟨i,hi,h'⟩ := h
  obtain ⟨j,hj,g'⟩ := g
  obtain ⟨e,p,q⟩ := z.separation_double hd hi _ hj
  rcases h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases g' with ⟨t,rfl⟩|⟨t,rfl⟩
  · exact congrArg (M.app x) (e t)
  · exact False.elim (p t)
  · exact False.elim (q t.symm)
  · exact congrArg (M.app y) (e (z.succ_inj t))

theorem interleave_graph (hd : doubling M d) (hx : M.Map x M.omega M.two)
    (hy : M.Map y M.omega M.two) :
    ∃ w, ∀ a b, M.mem a M.omega → M.mem b M.two →
      (M.atPair w a b ↔ BitSlot M d x y a b) ∧
      (∀ p, M.mem p w → ∃ t c, M.mem t M.omega ∧ M.mem c M.two ∧ p = M.ordered t c) := by
  obtain ⟨T,ht⟩ := z.prod_exists M.omega M.two
  let p := ex (ex (ex (both (orderedF 3 2 1) (both (.mem 0 4)
    (ex (both (graphF 6 1 0) (either
      (both (.eq 3 0) (graphF 7 1 2))
      (both (sucF 0 3) (graphF 8 1 2)))))))))
  obtain ⟨w,h⟩ := z.separation p
    (push M.omega (push d (push x (fun _ => y)))) T
  simp only [p,exH,bothH,orderedH z,memH,graphH z,eitherH,eqH,sucH z,push] at h
  refine ⟨w,fun a b ha hb => ⟨?_,fun t ht' => (ht _).mp ((h t).mp ht').1⟩⟩
  unfold Sets.atPair
  rw [h]
  constructor
  · rintro ⟨_,u,v,i,hp,hi,t,ht',q⟩
    obtain ⟨rfl,rfl⟩ := z.orderedEq hp
    refine ⟨i,hi,?_⟩
    rw [z.app_eq hd.1 ht']
    rcases q with ⟨g,m⟩|⟨g,m⟩
    · exact .inl ⟨g,(z.app_eq hx m).symm⟩
    · exact .inr ⟨g,(z.app_eq hy m).symm⟩
  · rintro ⟨i,hi,q⟩
    refine ⟨(ht _).mpr ⟨_,_,ha,hb,rfl⟩,a,b,i,rfl,hi,_,(hd.1.2 _ hi).2,?_⟩
    rcases q with ⟨g,m⟩|⟨g,m⟩
    · exact .inl ⟨g,(z.graph_iff hx hi).mpr m.symm⟩
    · exact .inr ⟨g,(z.graph_iff hy hi).mpr m.symm⟩

theorem join_exists (hc : maps M M.omega M.two C) (hd : doubling M d)
    (hx : M.mem x C) (hy : M.mem y C) : ∃ w, join M C d x y w := by
  have x' := (hc _).mp hx
  have y' := (hc _).mp hy
  obtain ⟨w,hw⟩ := z.interleave_graph hd x' y'
  have h0 := z.infinity.1.1
  have gr := (hw _ _ h0 (x'.2 _ h0).1).2
  have hb {a b : M.obj} (h : M.atPair w a b) : M.mem b M.two := by
    obtain ⟨u,v,_,hv,hp⟩ := gr _ h
    rw [(z.orderedEq hp).2]; exact hv
  have val {a b : M.obj} (ha : M.mem a M.omega) (hg : M.atPair w a b) :
      M.app w a = b := by
    apply z.application w a b hg
    intro c h
    exact z.slot_unique hd ((hw _ _ ha (hb h)).1.mp h) ((hw _ _ ha (hb hg)).1.mp hg)
  have pair (i : M.obj) (hi : M.mem i M.omega) :
      M.atPair w (M.app d i) (M.app x i) ∧ M.atPair w (M.succ (M.app d i)) (M.app y i) :=
    ⟨(hw _ _ (hd.1.2 i hi).1 (x'.2 i hi).1).1.mpr ⟨i,hi,.inl ⟨rfl,rfl⟩⟩,
      (hw _ _ (z.infinity.1.2 _ (hd.1.2 i hi).1) (y'.2 i hi).1).1.mpr ⟨i,hi,.inr ⟨rfl,rfl⟩⟩⟩
  refine ⟨w,(hc _).mpr ⟨?_,?_⟩,fun i hi => ⟨val (hd.1.2 i hi).1 (pair i hi).1,
    val (z.infinity.1.2 _ (hd.1.2 i hi).1) (pair i hi).2⟩⟩
  · intro t h
    obtain ⟨a,b,ha,_,rfl⟩ := gr _ h
    exact ⟨a,ha,by rw [val ha h]⟩
  · intro t ht
    obtain ⟨i,hi,rfl|rfl⟩ := z.parity hd ht
    · rw [val ht (pair i hi).1]
      exact ⟨(x'.2 _ hi).1,(pair i hi).1⟩
    · rw [val ht (pair i hi).2]
      exact ⟨(y'.2 _ hi).1,(pair i hi).2⟩
end ZF
#print axioms ZF.join_exists
#print axioms ZF.join_unique
end IU874
