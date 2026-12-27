import IU863Numbering
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 4800

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels
universe u
variable {M : Model.{u}}
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {x y z : Γ → Real M} {f g : Γ → M.obj}

namespace Prefix
variable {F : N M → Real M → Prop} {n m w : N M}

def Often (F : N M → Real M → Prop) (n w : N M) :=
  ∀ k, ∃ a, F k a ∧ Cyl a n = w

theorem oftenD (d : ChoiceDef M F) (v : Num A i) (h : Num A j) :
    D A (fun t => Often F (i t) (j t)) := by
  apply D.allN; apply D.exR
  let x := RV.view (V.last A.up)
  exact (d (Num.norm (V.last A)).up x).and ((cylD x v.up.up).eq h.up.up)

def move (F : N M → Real M → Prop) (n w : N M) :=
  if Often F (S n) (extend w 0) then extend w 0 else extend w 1

theorem stepMove (d : ChoiceDef M F) : Step (move F) := by
  intro Γ A i j v h
  have e (b : N M) : Num A (fun x => extend (j x) b) :=
    h.lo.s.cp ((Num.const _).cp h.hi)
  exact Num.cond (oftenD d v.s (e 0)) (e 0) (e 1)

def Desc (F : N M → Real M → Prop) :=
  ∀ k l, k ≤ l → ∀ a, F l a → F k a

theorem Often.step (p : Often F n w) (g : Desc F) :
    Often F (S n) (move F n w) := by
  unfold move
  split
  · assumption
  next q =>
    obtain ⟨j,t⟩ := not_forall.mp q
    intro k
    obtain ⟨a,r,v⟩ := p (plus j k)
    refine ⟨a,g _ _ (leQ _ _) _ r,?_⟩
    rw [cyl_extend,v]
    rcases Readout.bit_cases a n with z|z
    · exact (t ⟨a,g _ _ (leP _ _) _ r,by rw [cyl_extend,v,z]⟩).elim
    rw [z]

theorem Often.prefix (p : Often F n w) 
    {x : Real M} (u : Cyl x (S n) = move F n w) : Cyl x n = w := by
  obtain ⟨a,_,e⟩ := p 0
  have h : Level n w := ⟨a,e.symm⟩
  rw [cyl_extend] at u
  unfold move at u
  split at u <;> exact (extend_inj ⟨x,rfl⟩ h u).1

theorem compact (d : ChoiceDef M F) (g : Desc F) (h : ∀ n, ∃ a, F n a) :
    ∃ a, ∀ n, ∃ b, F n b ∧ Agree a b n := by
  let u := iter (cp 0 0) (move F)
  have r : Inside u := graph_exists (Num.iter (s:=fun _ => move F)
    (Num.const _) (Num.norm (V.root M))
    (stepMove d (Num.norm (V.last _)).up (Num.norm (V.last _))))
  have e (n) : u (S n) = move F n (u n) := iter_succ _ (stepMove d) _
  have p (n) : Often F n (u n) := by
    apply D.ind (r:=fun n => Often F n (u n)) _ _ _ n
    · exact oftenD d (Num.norm (V.root M)) ((FnV.fixed r).call (Num.norm (V.root M)))
    · intro k
      obtain ⟨a,v⟩ := h k
      refine ⟨a,v,?_⟩
      unfold u; rw [iter_zero _ (stepMove d)]
      exact (level_zero _).mp ⟨a,rfl⟩
    intro i t
    rw [e]
    exact t.step g
  have pre (n) (a : Real M) (q : Cyl a (S n) = u (S n)) : Cyl a n = u n :=
    (p n).prefix (by rw [← e]; exact q)
  have l (n) : lo (u n) = n := by
    obtain ⟨a,_,t⟩ := p n 0
    rw [← t,Cyl,lo_tab]
  have chain : Chain u := by
    refine ⟨r,fun n => by rw [l,l]; exact next _,fun n =>
      ⟨by rw [l,l]; exact .inr (next _),fun i t => ?_⟩⟩
    obtain ⟨a,_,v⟩ := p (S n) 0
    rw [l] at t
    rw [← pre n a v,← v,Cyl,Cyl,look_tab (bitIn _) t,look_tab (bitIn _) (trans t (next _))]
  have z : Inside (lim u) := by
    let v := Num.norm (V.root M)
    exact graph_exists (((FnV.fixed r).call v.s).look v)
  refine ⟨tape (lim u),fun n => ?_⟩
  obtain ⟨a,b,t⟩ := p n n
  refine ⟨a,b,fun i j => ?_⟩
  rw [z.bit_tape,chain.readout (n:=n) (by rwa [l]),← t,Cyl,look_tab (bitIn _) j,bit_bool]

def BiDef (M : Model.{u}) (P : N M → Real M → Real M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x y : Γ → Real M},
    Num A i → RV A x → RV A y → D A (fun a => P (i a) (x a) (y a))

theorem compact_pair {P : N M → Real M → Real M → Prop}
    (d : BiDef M P) (g : ∀ i j, i ≤ j → ∀ a b, P j a b → P i a b)
    (h : ∀ n, ∃ a b, P n a b) :
    ∃ a b, ∀ n, ∃ r s, P n r s ∧ Agree a r n ∧ Agree b s n := by
  obtain ⟨a,v⟩ := compact (F:=fun n r => ∃ s, P n r s)
    (fun i x => D.exR (d i.up x.up (RV.view (V.last _))))
    (fun i j h r ⟨s,t⟩ => ⟨s,g i j h r s t⟩) h
  have l (n) : ∃ s r, P n r s ∧ Agree a r n := by
    obtain ⟨r,⟨s,t⟩,u⟩ := v n
    exact ⟨s,r,t,u⟩
  obtain ⟨b,w⟩ := compact (F:=fun n s => ∃ r, P n r s ∧ Agree a r n)
    (fun i y => D.exR ((d i.up (RV.view (V.last _)) y.up).and
      (agreeD (RV.const _) (RV.view (V.last _)) i.up)))
    (fun i j h s ⟨r,t,u⟩ => ⟨r,g i j h r s t,u.mono h⟩) l
  refine ⟨a,b,fun n => ?_⟩
  obtain ⟨s,⟨r,t,u⟩,q⟩ := w n
  exact ⟨r,s,t,u,q⟩
end Prefix

end IU863.Labels
end
