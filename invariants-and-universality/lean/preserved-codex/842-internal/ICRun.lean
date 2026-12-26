import ICPlan

namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k l n m f g p q u v t s U B A T C D H F : V}

def ride (z w g H F s x i t : V) :=
  ∃ j u, succ i j ∧ seq w j u ∧ G u z s ∧ G u i t ∧
    ∀ k l a b, e k i → succ k l → G u k a → G u l b →
      (¬ e k x ∧ edge z g H F z a b) ∨ (e k x ∧ edge z g H F w a b)

theorem ride.change (r : ride z w g H F s x i t) (p : agrees i x y) :
    ride z w g H F s y i t := by
  obtain ⟨j,u,ij,pu,us,ut,m⟩ := r
  refine ⟨j,u,ij,pu,us,ut,?_⟩
  intro k l a b ki kl ka lb
  rw [← p _ ki]
  exact m _ _ _ _ ki kl ka lb

namespace ZF
variable (h : ZF z w)
include h

theorem rideInit (g H F x : V) (ns : N w s) : ride z w g H F s x z s := by
  obtain ⟨j,_,sj⟩ := h.next h.zero
  obtain ⟨a,⟨pa,_,as'⟩,_⟩ := h.append (h.emptySeq z).1 sj ns
  exact ⟨j,a,sj,pa,as',as',fun _ _ _ _ k => (h.empty _ k).elim⟩

omit h in
theorem rideZero (r : ride z w g H F s x z t) : t = s := by
  obtain ⟨j,u,sj,pu,us,ut,_⟩ := r
  exact fn.unique pu ut us ((sj _).mpr (.inr rfl))

theorem rideNext (ni : N w i) (ij : succ i j) (r : ride z w g H F s x i t)
    (nb : N w b) (leg : (¬e i x ∧ edge z g H F z t b) ∨ (e i x ∧ edge z g H F w t b)) :
    ride z w g H F s x j b := by
  obtain ⟨j',u,ij',pu,us,ut,m⟩ := r
  have jj := h.uniqueSucc ij ij'
  subst j'
  obtain ⟨k,_,jk⟩ := h.next (h.nextMem ni ij)
  obtain ⟨v,⟨pv,uv,vb⟩,_⟩ := h.append pu jk nb
  refine ⟨k,v,jk,pv,us.liftSub uv,vb,?_⟩
  intro n l a c nj nl na lc
  rcases (ij n).mp nj with inn|rfl
  · exact m n l a c inn nl (readSub pu pv uv nj na)
      (readSub pu pv uv ((ij l).mpr (h.succLe ni nl inn)) lc)
  · have lj := h.uniqueSucc nl ij
    subst l
    rw [fn.unique pv na (ut.liftSub uv) (fn.typed pv na).1,
      fn.unique pv lc vb (fn.typed pv lc).1]
    exact leg

theorem rideAt (nj : N w j) (ij : e i j) (r : ride z w g H F s x j t) :
    ∃ a, ride z w g H F s x i a ∧ (succ i j →
        (¬e i x ∧ edge z g H F z a t) ∨ (e i x ∧ edge z g H F w a t)) := by
  obtain ⟨l,u,jl,pu,us,ut,step⟩ := r
  have ni := h.natSub nj i ij
  obtain ⟨k,nk,ik⟩ := h.next ni
  have kl := (jl _).mpr (h.succLe nj ik ij)
  obtain ⟨v,pv,vu⟩ := h.partSeq pu (h.nextMem nj jl) kl
  obtain ⟨a,va⟩ := fn.val pv ((ik _).mpr (.inr rfl))
  have zv := (ik z).mpr (h.zeroLe ni |>.imp_right Eq.symm)
  refine ⟨a,⟨k,v,ik,pv,readSub pv pu vu zv us,va,?_⟩,?_⟩
  · exact fun n l a b m nl na lb =>
      step _ _ _ _ (h.transNat nj _ ij _ m) nl (na.liftSub vu) (lb.liftSub vu)
  · intro sk
    exact step _ _ _ _ ij sk (va.liftSub vu) ut

theorem rideLast (ni : N w i) (ij : succ i j) (r : ride z w g H F s x j t) :
    ∃ a, ride z w g H F s x i a ∧
      ((¬e i x ∧ edge z g H F z a t) ∨ (e i x ∧ edge z g H F w a t)) := by
  obtain ⟨a,pa,m⟩ := h.rideAt (h.nextMem ni ij) ((ij _).mpr (.inr rfl)) r
  exact ⟨a,pa,m ij⟩

theorem rideUnique (co : Codec w g H) (pf : plan z w g H D F)
    (ni : N w i) (r : ride z w g H F s x i a) (r' : ride z w g H F s x i b) : a = b := by
  have : Nonempty V := ⟨z⟩
  refine h.induct (fun i => ∀ a b, ride z w g H F s x i a → ride z w g H F s x i b → a = b)
    (by fm) (fun _ _ u v => (rideZero u).trans (rideZero v).symm) ?_ i ni a b r r'
  intro k l nk kl ih a b p q
  obtain ⟨u,pu,ua⟩ := h.rideLast nk kl p
  obtain ⟨v,pv,vb⟩ := h.rideLast nk kl q
  have eq := ih _ _ pu pv
  subst v
  rcases ua with ⟨no,ua⟩|⟨yes,ua⟩ <;> rcases vb with ⟨no',ub⟩|⟨yes',ub⟩
  · exact edgeUnique co pf ua ub
  · exact (no yes').elim
  · exact (no' yes).elim
  · exact edgeUnique co pf ua ub
end ZF
end IU842
