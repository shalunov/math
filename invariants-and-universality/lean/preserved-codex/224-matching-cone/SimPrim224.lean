import SimOps224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
open IU823FO.Machine
variable {x y W r₀ : Real M} {o g h p q : Fn M} {j : M.obj} {m n w i : N M}
variable {a₀ b₀ c₀ : N M}

macro "track224" : tactic => `(tactic| repeat' first
  | with_reducible apply agreeD | with_reducible apply cylD
  | with_reducible apply unwordD | with_reducible apply RV.const | fo6)

theorem tracksD {u : Γ → Real M} {a : Γ → Fn M} {b c : Γ → N M}
    (v : RV A u) (d : FnV A a) (e : Num A b) (f : Num A c) :
    D A (fun t => Tracks (u t) (a t) (b t) (c t)) := by
  obtain ⟨z,k,rfl⟩ := d.repr
  unfold Tracks
  track224 <;> first | exact v.up | exact v.up.up

def primStep (h : Fn M) (w x j t : N M) :=
  if t = 0 then 0 else h (cp w (cp x (cp j (pred t))))

def walkSim (g h : Fn M) (w x n : N M) :=
  iter (g (cp w x)) (primStep h w x) n

def recur (g h : Fn M) (i : N M) := walkSim g h (lo i) (lo (hi i)) (hi (hi i))

theorem recurC (a : Computes o g) (b : Computes o h) : Computes o (recur g h) :=
  let v := Computes.ident (o:=o)
  Computes.loop (s:=fun i => primStep h (lo i) (lo (hi i))) v.right.right
    (a.ap (v.left.pair v.right.left))
    (v.right.right.ifz (Computes.kon _) (b.ap (v.left.left.pair
      (v.left.right.left.pair (v.right.left.pair v.right.right.prev)))))

theorem prim_sim (a : Sim r₀ g p) (b : Sim r₀ h q)
    (ag : Inside g) (ah : Inside h) (ap : Inside p) (aq : Inside q) :
    Sim r₀ (recur g h) (fun i => iter (p (lo i))
      (fun j t => q (cp (lo i) (cp j t))) (hi i)) := by
  intro k
  let l := lo k
  have u (w) : Step (primStep h w l) := by
    obtain ⟨z,rfl⟩ := ah.repr; intro Γ A i j d e; unfold primStep; fw
  have v : Step (fun j t => q (cp l (cp j t))) := by
    obtain ⟨z,rfl⟩ := aq.repr; intro Γ A i j d e; fw
  let R := fun n => Tracks r₀ (fun i => walkSim g h (lo i) l n) k
    (iter (p l) (fun j t => q (cp l (cp j t))) n)
  have d : D (base M) (fun z => R (asN M z)) := by
    obtain ⟨_,rfl⟩ := ag.repr
    obtain ⟨_,rfl⟩ := ah.repr
    obtain ⟨_,rfl⟩ := ap.repr
    obtain ⟨_,rfl⟩ := aq.repr
    unfold R walkSim primStep
    apply tracksD (RV.const _) _ (Num.const _) _ <;> try unfold FnV
    all_goals fw
  have h₀ : R 0 := by
    unfold R Tracks walkSim
    simp only [lo_cp,iter_zero _ (u _),iter_zero (s:=fun j t => q (cp l (cp j t))) (p l) v]
    exact a l
  have hs (n) (ih : R n) : R (S n) := by
    let z := iter (p l) (fun j t => q (cp l (cp j t))) n
    have eq (w) : walkSim g h w l (S n) = primStep h w l n (walkSim g h w l n) :=
      iter_succ _ (u w) _
    unfold R at *
    rw [iter_succ _ v]
    constructor
    · intro m
      simp only [lo_cp,eq,primStep]
      have u₀ := ih.1 m
      simp only [lo_cp] at u₀
      rcases u₀ with u₀|u₀
      · exact .inl (ite_eq_left u₀)
      rw [u₀,ite_eq_right (sn _),pred_s]
      exact (b _).1 m
    apply (ih.st.and (b (cp l (cp n z))).st).imp
    intro w s
    simp only [lo_cp] at s
    simp only [lo_cp,eq,primStep,s.1,ite_eq_right (sn _),pred_s]
    exact s.2
  have hh := D.ind (r:=R) d h₀ hs (hi k)
  unfold R Tracks at hh
  simp only [lo_cp] at hh
  unfold Tracks recur
  simp only [lo_cp,hi_cp]
  exact hh

end Joined224
