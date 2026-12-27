import ConePlay824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3900000
set_option maxRecDepth 5500
open IU16410 IU823FO IU821FO IU8111 IU8111DC.Packed IU824Pick
noncomputable section
namespace Brief824.Degree.ConeMachine
open Syntax Run Relative
universe u
variable {M : Model.{u}} (h : ZF M.toSets)
variable {q : Program M.toSets} {y : M.obj} {n a b c d : N M} {i j k l : Nat}
abbrev num (M : Model.{u}) := number M.toSets

def atFour (q : Program M.toSets) (y : M.obj) (n : N M) (i : Nat) (a b c d : N M) :=
  ∃ v, flight q y n.v (num M i) v ∧ regVec M.toSets v ∧
    M.app v (num M 0) = a.v ∧ M.app v (num M 1) = b.v ∧
    M.app v (num M 2) = c.v ∧ M.app v (num M 3) = d.v

include h
theorem atFourD (pr : program q) (ry : real M.toSets y) (n : N M) (i : Nat)
    {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M}
    (u : Num A a) (v : Num A b) (w : Num A c) (t : Num A d) :
    D A (fun x => atFour q y n i (a x) (b x) (c x) (d x)) := by
  apply D.ex
  let s := fun x : Γ × M.obj => push x.2 (push (num M i) (push M.empty (push M.empty
    (push M.empty (push M.empty (push M.empty (push M.empty (flightCtx q y n.v))))))))
  have f : D A.up (fun x => flight q y n.v (num M i) x.2) :=
    (PlayCode.syntaxD flightF s (by rintro (_|j); exact V.last _; exact V.const _)).congr
      fun _ => flight_ok h pr ry _ _ _ _ _ _ _ _ _
  let p := fun x : Γ × M.obj => push x.2 (fun _ => M.omega)
  have m : D A.up (fun x => regVec M.toSets x.2) :=
    (PlayCode.syntaxD (mapGraph 0 1 1) p (by rintro (_|j); exact V.last _; exact V.const _)).congr
      fun _ => mapGraph_ok h ..
  have r {a : Γ → N M} (u : Num A a) (j : Nat) :
      D A.up (fun x => M.atPair x.2 (num M j) (a x.1).v) :=
    ((V.const _).ord u.up.v).mem (V.last A)
  refine (f.and (m.and ((r u 0).and ((r v 1).and ((r w 2).and (r t 3)))))).congr ?_
  intro x
  refine and_congr Iff.rfl (and_congr_right fun g => ?_)
  exact and_congr (h.cell_app g (number_nat h 0) _) (and_congr (h.cell_app g (number_nat h 1) _)
    (and_congr (h.cell_app g (number_nat h 2) _) (h.cell_app g (number_nat h 3) _)))

def get (j : Nat) (a b c d : N M) := match j with
  | 0 => a | 1 => b | 2 => c | _ => d

omit h in
theorem fetch {v : M.obj} (m : M.app v (num M 0) = a.v ∧ M.app v (num M 1) = b.v ∧
    M.app v (num M 2) = c.v ∧ M.app v (num M 3) = d.v) (e : j < 4) :
    M.app v (num M j) = (get j a b c d).v := by
  rcases j with _|_|_|_|j
  · exact m.1
  · exact m.2.1
  · exact m.2.2.1
  · exact m.2.2.2
  · omega

theorem write {op : Nat} (z : machineLine q i op j k l) (e : j < 4)
    (r : atFour q y n i a b c d) (x : N M) (t : Nat)
    (m : (op = 0 ∧ t = k ∧ x = S (get j a b c d)) ∨ (op = 1 ∧ t = l ∧ get j a b c d = S x)) :
    atFour q y n t (if j = 0 then x else a) (if j = 1 then x else b)
      (if j = 2 then x else c) (if j = 3 then x else d) := by
  obtain ⟨v,p,g,f⟩ := r
  obtain ⟨w,u,b',s⟩ := change_reg h g (number_nat h j) x.ok
  have aux (i : Nat) (a : N M) (a' : M.app v (num M i) = a.v) :
      M.app w (num M i) = (if j = i then x else a).v := by
    split
    · subst i; exact s
    · exact (b' _ (number_nat h i) (fun r => by apply ‹j ≠ i›; exact (number_inj h r).symm)).trans a'
  refine ⟨w,flight_more h p z.1 (number_nat h t) u ?_,u,aux _ _ f.1,aux _ _ f.2.1,
    aux _ _ f.2.2.1,aux _ _ f.2.2.2⟩
  refine ⟨by rw [z.2.2.1]; exact b',?_⟩
  rw [z.2.2.1,fetch f e,s]
  rcases m with ⟨rfl,rfl,u'⟩|⟨rfl,rfl,u'⟩
  · exact .inl ⟨z.2.1,z.2.2.2.1.symm,congrArg N.v u'⟩
  · exact .inr (.inl ⟨z.2.1,.inr ⟨congrArg N.v u',z.2.2.2.2.symm⟩⟩)

theorem inc (z : machineLine q i 0 j k l) (e : j < 4) (r : atFour q y n i a b c d) :
    atFour q y n k (if j = 0 then S a else a) (if j = 1 then S b else b)
      (if j = 2 then S c else c) (if j = 3 then S d else d) := by
  have g := write h z e r (S (get j a b c d)) k (.inl ⟨rfl,rfl,rfl⟩)
  rcases j with _|_|_|_|j <;> first | exact g | omega

theorem dec (z : machineLine q i 1 j k l) (e : j < 4) (r : atFour q y n i a b c d)
    (x : N M) (v : get j a b c d = S x) :
    atFour q y n l (if j = 0 then x else a) (if j = 1 then x else b)
      (if j = 2 then x else c) (if j = 3 then x else d) :=
  write h z e r x l (.inr ⟨rfl,rfl,v⟩)

theorem stop (z : machineLine q i 1 j k l) (e : j < 4) (r : atFour q y n i a b c d)
    (v : get j a b c d = 0) : atFour q y n k a b c d := by
  obtain ⟨U,p,g,f⟩ := r
  refine ⟨U,flight_more h p z.1 (number_nat h k) g ?_,g,f⟩
  refine ⟨fun _ _ _ => rfl,.inr (.inl ⟨z.2.1,.inl ⟨?_,z.2.2.2.1.symm,rfl⟩⟩)⟩
  rw [z.2.2.1,fetch f e,v]
  rfl

theorem ask (z : machineLine q i 2 j k l) (e : j < 4) (r : atFour q y n i a b c d)
    (t : Nat) (v : (M.app y (get j a b c d).v = M.one ∧ t = k) ∨
      (M.app y (get j a b c d).v = M.empty ∧ t = l)) : atFour q y n t a b c d := by
  obtain ⟨U,p,g,f⟩ := r
  refine ⟨U,flight_more h p z.1 (number_nat h t) g ?_,g,f⟩
  refine ⟨fun _ _ _ => rfl,.inr (.inr ⟨by rw [z.2.1]; exact h.no_loop _,rfl,?_⟩)⟩
  rw [z.2.2.1,fetch f e,z.2.2.2.1,z.2.2.2.2]
  rcases v with ⟨u,rfl⟩|⟨u,rfl⟩
  · exact .inl ⟨u,rfl⟩
  · exact .inr ⟨u,rfl⟩
end Brief824.Degree.ConeMachine
