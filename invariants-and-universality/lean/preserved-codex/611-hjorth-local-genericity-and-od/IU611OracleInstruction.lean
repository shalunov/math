import IU611OracleBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open IU16410
noncomputable section
namespace IU611.Hjorth
universe u
open IU611.L IU611.Martin
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}


open IU823FO Classical
namespace Bridge
variable {K : Bridge N M} {o a : Program N} {O A : Program M} {W : N.obj}

theorem Rel.eqZero (h : K.Rel a A) (i : Numbers N) : a i = 0 ↔ A (K.send i) = 0 := by
  rw [←h,←K.zero]
  exact ⟨congrArg _,K.inj⟩

theorem simulate (ho : K.Rel o O) (ht : K.Rel a A) (inside : Inside O)
    (earlier : ∀ f : Program N, Table W f → ∃ F : Program M, K.Rel f F ∧ Computes O F)
    (op : Instruction o W a) : Computes O A := by
  rcases op with rfl|rfl|⟨n,rfl⟩|⟨f,hf,r⟩|⟨f,g,hf,hg,r⟩|⟨f,g,h,hf,hg,hh,rfl⟩
  · rw [ht.unique ho];exact Computes.self inside
  · have v : K.Rel id id := fun _ => rfl
    rw [ht.unique v];exact Computes.ident
  · have v : K.Rel (fun _ => n) (fun _ => K.send n) := fun _ => rfl
    rw [ht.unique v];exact Computes.kon _
  · obtain ⟨F,p,u⟩ := earlier _ hf
    rcases r with rfl|rfl|rfl|l
    · have v : K.Rel (fun i => S (f i)) (fun i => S (F i)) := by
        intro i;dsimp;rw [K.succ,p]
      rw [ht.unique v];exact u.succ
    · have v : K.Rel (fun i => lo (f i)) (fun i => lo (F i)) := by
        intro i;dsimp;rw [K.left,p]
      rw [ht.unique v];exact u.left
    · have v : K.Rel (fun i => hi (f i)) (fun i => hi (F i)) := by
        intro i;dsimp;rw [K.right,p]
      rw [ht.unique v];exact u.right
    apply u.search
    intro i
    obtain ⟨i,rfl⟩ := K.onto i
    rw [←ht,←K.pair,←p.eqZero]
    refine ⟨(l i).1,?_⟩
    intro j hj
    obtain ⟨j,rfl⟩ := K.onto j
    rw [←K.pair]
    exact mt (p.eqZero _).mpr ((l i).2 _ (K.lt.mp hj))
  · obtain ⟨F,p,u⟩ := earlier _ hf
    obtain ⟨G,q,v⟩ := earlier _ hg
    rcases r with rfl|rfl|rfl
    · have e : K.Rel (fun i => f (g i)) (fun i => F (G i)) := by
        intro i;dsimp;rw [p,q]
      rw [ht.unique e];exact u.ap v
    · have e : K.Rel (fun i => cp (f i) (g i)) (fun i => cp (F i) (G i)) := by
        intro i;dsimp;rw [K.pair,p,q]
      rw [ht.unique e];exact u.pair v
    have e : K.Rel (Prim f g) (Prim F G) :=
      K.prim (by obtain ⟨_,_,h⟩ := hg; exact ⟨_,h⟩) v.1 p q
    rw [ht.unique e];exact u.prim v
  obtain ⟨F,p,u⟩ := earlier _ hf
  obtain ⟨G,q,v⟩ := earlier _ hg
  obtain ⟨H,r,w⟩ := earlier _ hh
  have e : K.Rel (fun i => if f i = 0 then g i else h i)
        (fun i => if F i = 0 then G i else H i) := by
      intro i
      dsimp
      by_cases l : f i = 0
      · rw [ite_eq_left l,ite_eq_left ((p.eqZero i).mp l),q]
      rw [ite_eq_right l,ite_eq_right (mt (p.eqZero i).mpr l),r]
  rw [ht.unique e];exact u.ifz v w
end Bridge

end IU611.Hjorth
