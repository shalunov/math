import IU622Mycielski
open IU16410 IU823FO Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU622F
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l r : Γ → N M} {f g : Γ → M.obj}

def Rect (M : Model.{u}) (m : N M) (x y : M.obj) (w : N M) :=
  (∀ i, i < m → Fits M (read M x i.v) (look w i)) ∧ Fits M y (look w m)

theorem split_generic {W C : M.obj} (hc : CantorDomain M C) (d : Dense (M:=M) W) :
    ∃ P K, IU622.CantorCopy (native M) C P ∧ IU622.CantorCopy (native M) C K ∧
      M.sub P C ∧ M.sub K C ∧ (∀ y, M.mem y K → ¬M.mem y P) ∧
      ∀ m j : N M, ∀ x y, (native M).Map x m.v P → (native M).InjOn x m.v → M.mem y K →
        ∃ w, Cell W m j w ∧ Rect M m x y w := by
  obtain ⟨B,hB,g⟩ := mycielski hc d
  obtain ⟨P,K,p,k,hp,hk,pb,kb,dis⟩ := IU622.split_copy (zf M) hc hB
  refine ⟨P,K,p,k,hp,hk,dis,?_⟩
  intro m j x y hx inj hy
  obtain ⟨t,ht,sub,atY⟩ := IU622.extend (zf M) (IU622.enlarge hx pb) (kb _ hy)
  have last : read M t m.v = y := (IU622.value (zf M) ht atY).2.symm
  have old : ∀ i, M.mem i m.v → read M t i = read M x i :=
    fun _ h => (IU622.value (zf M) ht (sub _ (hx.2 _ h).2)).2.symm
  have miss : ∀ i, M.mem i m.v → read M t i ≠ read M t m.v := by
    intro i hi e
    have a : M.mem (read M x i) P := (hx.2 _ hi).1
    rw [← old i hi,e,last] at a
    exact dis _ hy a
  have unique : (native M).InjOn t (S m).v := by
    intro a b ha hb e
    change read M t a = read M t b at e
    rcases (IU622.mem_succ (zf M) _ _).mp ha with u|rfl <;>
      rcases (IU622.mem_succ (zf M) _ _).mp hb with v|rfl
    · rw [old a u,old b v] at e; exact inj _ _ u v e
    · exact (miss _ u e).elim
    · exact (miss _ v e.symm).elim
    · rfl
  obtain ⟨w,hw,fit⟩ := g m j t ht unique
  refine ⟨w,hw,fun i hi => ?_,?_⟩
  · rw [← old i.v hi]
    exact fit i (ltS.mpr (.inr hi))
  · rw [← last]
    exact fit m (next _)

variable {u : IU622.Mode}
/-- One internal dense-open table witnessing smallness of the precise
aggregate, without a perfect set or any omitted-family datum. -/
def AvoidanceCode (L : IU622.Data (native M) u) (W : M.obj) :=
  Dense (M:=M) W ∧ ∀ m : N M, ∀ x y, (native M).Map x m.v L.C → M.mem y L.C →
    IU622.AnyBad (native M) u L.E L.C L.D L.F L.δ L.κ m.v x y →
      ∃ j, ∀ w, Cell W m j w → ¬ Rect M m x y w

def Miss (M : Model.{u}) (u : IU622.Mode) (out K T : M.obj) :=
  (∀ y, M.mem y K → ¬IU622.Hits (native M) u out y) ∧ (u = .tagged → ¬M.mem out T)

def Omission (L : IU622.Data (native M) u) (P K S' T : M.obj) :=
  IU622.CantorCopy (native M) L.C P ∧ IU622.CantorCopy (native M) L.C K ∧
  M.sub P L.C ∧ M.sub K L.C ∧ (∀ y, M.mem y K → ¬M.mem y P) ∧
  IU622.Restriction (native M) L.E L.C L.κ P S' ∧
  IU622.Restriction (native M) L.E L.C L.κ K T ∧
  ∀ i n a, M.mem i L.δ → M.mem n M.omega → (native M).Map a n S' →
    Miss M u (read M (read M L.F i) a) K T

def GoodSplit (M : Model.{u}) (C W P K : M.obj) :=
  IU622.CantorCopy (native M) C P ∧ IU622.CantorCopy (native M) C K ∧
  M.sub P C ∧ M.sub K C ∧ (∀ y, M.mem y K → ¬M.mem y P) ∧
  ∀ m j : N M, ∀ x y, (native M).Map x m.v P → (native M).InjOn x m.v → M.mem y K →
    ∃ w, Cell W m j w ∧ Rect M m x y w

theorem read_split (L : IU622.Data (native M) u) {W P K : M.obj}
    (cert : AvoidanceCode L W) (s : GoodSplit M L.C W P K) :
    ∃ S' T, Omission L P K S' T := by
  obtain ⟨p,k,hp,hk,dis,g⟩ := s
  obtain ⟨H,eq,h⟩ := L.all_restrictions (zf M)
  obtain ⟨S',r,e⟩ := h _ hp
  obtain ⟨T,q,_⟩ := L.restrictions (zf M) hk
  have safe : ∀ m x y, M.mem m M.omega → (native M).Map x m P → (native M).InjOn x m →
      M.mem y K → ¬IU622.AnyBad (native M) u L.E L.C L.D L.F L.δ L.κ m x y := by
    intro m x y hm hx ox hy b
    obtain ⟨j,z⟩ := cert.2 ⟨m,hm⟩ x y (IU622.enlarge hx hp) (hk _ hy) b
    obtain ⟨w,hw,fit⟩ := g ⟨m,hm⟩ j x y hx ox hy
    exact z w hw fit
  refine ⟨S',T,p,k,hp,hk,dis,r,q,?_⟩
  intro i n a hi hn ha
  constructor
  · intro y hy hit
    obtain ⟨m,x,hm,hx,ox,b⟩ := (e y (hk _ hy)).mp ⟨i,n,a,hi,hn,ha,hit⟩
    exact safe m x y hm hx ox hy ((eq _ _ _).mp b)
  · intro mode hit
    subst u
    obtain ⟨m,x,y,hm,hx,ox,hy,b⟩ :=
      (IU622.full_tagged_family (zf M) L hp hk r q).mp ⟨i,n,a,hi,hn,ha,hit⟩
    exact safe m x y hm hx ox hy b

theorem omission_of_code (L : IU622.Data (native M) u) {W : M.obj}
    (cert : AvoidanceCode L W) : ∃ P K S' T, Omission L P K S' T := by
  obtain ⟨P,K,s⟩ := split_generic (M:=M) (C:=L.C) L.cantor cert.1
  exact ⟨P,K,read_split L cert s⟩

end IU622F
