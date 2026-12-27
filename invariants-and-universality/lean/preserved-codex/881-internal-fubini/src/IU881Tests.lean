import IU881BallotCode
/-! Run bounded arithmetic tests by the same model's machines. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}

open IU821FO Computes
variable {p c y : Real M} {o G L B F' f' g' h' : Fn M}

variable {P₀ Q₀ : N M → Prop}

def tests (o : Fn M) (P : N M → Prop) := ∃ u, Computes o u ∧ ∀ i, u i = 0 ↔ P i

theorem tests.lt (a : Computes o G) (b : Computes o L) :
    tests o fun i => G i < L i :=
  ⟨_,a.succ.cut b,fun _ => (cut_le _ _).trans Sle⟩

theorem tests.neg (a : tests o P₀) : tests o fun i => ¬ P₀ i := by
  obtain ⟨u,v,e⟩ := a
  refine ⟨_,v.ifz (kon 1) (kon 0),fun i => ?_⟩
  dsimp only
  rw [← e]; split
  next h => exact iff_of_false nz (fun n => n h)
  next h => exact iff_of_true rfl h

theorem tests.imp (a : tests o P₀) (b : tests o Q₀) : tests o fun i => P₀ i → Q₀ i := by
  obtain ⟨u,v,e⟩ := a; obtain ⟨t,w,b⟩ := b
  refine ⟨_,v.ifz w (kon 0),fun i => ?_⟩
  dsimp only
  rw [← e,← b]; split
  next h => exact (imp_iff_right h).symm
  next h => exact iff_of_true rfl (fun u => (h u).elim)

theorem tests.and (a : tests o P₀) (b : tests o Q₀) : tests o fun i => P₀ i ∧ Q₀ i := by
  obtain ⟨u,v,e⟩ := a; obtain ⟨t,w,b⟩ := b
  refine ⟨_,v.ifz w (kon 1),fun i => ?_⟩
  dsimp only
  rw [← e,← b]; split
  next h => exact (and_iff_right h).symm
  next h => exact iff_of_false nz (fun u => h u.1)

theorem tests.eq (a : Computes o G) (b : Computes o L) :
    tests o fun i => G i = L i := by
  obtain ⟨u,v,e⟩ := (tests.lt a b).neg.and (tests.lt b a).neg
  refine ⟨u,v,fun i => (e i).trans ?_⟩
  exact ⟨fun z => anti ((total _ _).resolve_right z.2) ((total _ _).resolve_right z.1),
    fun z => by dsimp only at *; rw [z]; exact ⟨ir _,ir _⟩⟩

def verifyStep (u : Fn M) (i j t : N M) := if t = 0 then u (cp i j) else t

theorem verify_step (a : Inside G) (i : N M) : Step (verifyStep G i) :=
  fun j t => Num.cond (t.eq (Num.const _)) ((FnV.fixed a).call ((Num.const _).cp j)) t

theorem verify_iff (a : Inside G) (i n : N M) :
    iter 0 (verifyStep G i) n = 0 ↔ ∀ j, j < n → G (cp i j) = 0 := by
  apply D.ind (r:=fun n => iter 0 (verifyStep G i) n = 0 ↔
    ∀ j, j < n → G (cp i j) = 0) _ _ _ n
  · have t := Num.norm (V.root M)
    apply D.iff ((Num.iter (s:=fun _ => verifyStep G i) (Num.const _) t
      (verify_step a i (Num.norm (V.last _).up) (Num.norm (V.last _)))).eq (Num.const _))
    apply D.allN
    have j := Num.norm (V.last (base M))
    exact (j.lt t.up).imp (((FnV.fixed a).call ((Num.const _).cp j)).eq (Num.const _))
  · exact iff_of_true (iter_zero _ (verify_step a i)) (fun j u => (lt0 j u).elim)
  intro j h
  rw [iter_succ _ (verify_step a i),verifyStep]
  split
  next u =>
    exact ⟨fun v l e => (ltS.mp e).elim (fun t => t.symm ▸ v) (h.mp u l),
      fun t => t j (next _)⟩
  next u =>
    exact iff_of_false u (fun e => u (h.mpr fun l r => e l (trans r (next _))))

theorem tests.bounded {P : N M → N M → Prop} (a : Computes o L)
    (b : tests o (fun t => P (lo t) (hi t))) :
    tests o (fun i => ∀ j, j < L i → P i j) := by
  obtain ⟨u,c,d⟩ := b
  have e := loop (s:=verifyStep u) a (kon 0)
    (ident.right.right.ifz (c.ap (ident.left.pair ident.right.left)) ident.right.right)
  refine ⟨_,e,fun i => (verify_iff c.1 _ _).trans ?_⟩
  exact forall_congr' fun j => imp_congr_right fun _ => by simp only [d,lo_cp,hi_cp]

end IU881.Freeze
