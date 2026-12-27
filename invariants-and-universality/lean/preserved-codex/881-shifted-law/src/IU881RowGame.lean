import IU881ShiftLaw
/-! Uniformize a computed input position over the Martin variable.
The first move names a position. Both players can place the entire
test real on their own track, even with that first move constrained. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v : M.obj} {k n m l : N M}


def tested (B : M.obj) (p q : Fn M) :=
  M.mem (M.ordered (lo (p 0)).v (degree (join (witness p) (tape q)))) B

theorem row_game (M : Model.{u}) (B : M.obj) :
    ∃ W, (∀ t, M.mem t W → ∃ p q, pairPlay (M:=M) p q t) ∧
      ∀ p q : Fn M, Inside p → Inside q →
        ((∃ t, pairPlay p q t ∧ M.mem t W) ↔ tested B p q) := by
  let C := M.power (M.power (M.power M.omega))
  let R := fun t => ∃ f g, t = M.ordered f g ∧ Graph (val M f) f ∧ Graph (val M g) g ∧
    tested B (val M f) (val M g)
  have d : D (base M) R := by
    unfold R
    apply D.ex; apply D.ex; apply D.and; · fo
    apply D.and; · fg
    apply D.and; · fg
    unfold tested
    apply V.mem _ (V.const _)
    apply V.ord
    · fd
    · exact V.degree (joinV (FnV.rd (V.last _).up).response.tape (FnV.rd (V.last _)).tape)
  obtain ⟨W,h⟩ := sep (cross M C C) d
  refine ⟨W,fun t ht => ?_,fun p q hp hq => ⟨?_,?_⟩⟩
  · obtain ⟨f,g,e,a,b,_⟩ := ((h _).mp ht).2
    exact ⟨_,_,f,g,a,b,e⟩
  · rintro ⟨_,⟨f,g,hf,hg,rfl⟩,e⟩
    obtain ⟨_,_,k,_,_,l⟩ := ((h _).mp e).2
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) k
    rwa [hf.fun_eq,hg.fun_eq] at l
  · intro yes
    obtain ⟨f,hf⟩ := hp
    obtain ⟨g,hg⟩ := hq
    exact ⟨_,⟨_,_,hf,hg,rfl⟩,(h _).mpr ⟨in_cross (graph_bound hf) (graph_bound hg),
      f,g,rfl,by rwa [hf.fun_eq],by rwa [hg.fun_eq],by rwa [hf.fun_eq,hg.fun_eq]⟩⟩

open Computes
variable {x : Real M} {s : Fn M}

theorem tape_of_bits (x : Real M) : tape (bit x) = x :=
  Real.by_bit fun i => ((bitIn x).bit_tape i).trans (bit_bool x i)

theorem first_run (hs : Computes (bit x) s) :
    ∃ p q : Fn M, Inside p ∧ Inside q ∧
      (∀ i, p i = s (cp i (history p q i))) ∧
      lo (p 0) = lo (s (cp 0 0)) ∧
      degree (join (witness p) (tape q)) = degree x := by
  let q := bit x
  have hq : Computes (bit x) q := Computes.self (bitIn x)
  let g := fun i h => cp h (cp (s (cp i h)) (q i))
  have hg : Step g := fun i h => h.cp (((FnV.fixed hs.1).call (i.cp h)).cp ((FnV.fixed hq.1).call i))
  let a := iter 0 g
  have ha : Computes (bit x) a :=
    loop (s:=fun _ => g) ident (kon 0)
      (ident.right.right.pair ((hs.ap (ident.right.left.pair ident.right.right)).pair
        (hq.ap ident.right.left)))
  let p := fun i => s (cp i (a i))
  have hp : Computes (bit x) p := hs.ap (ident.pair ha)
  have z : a 0 = 0 := iter_zero _ hg
  refine ⟨p,q,hp.1,hq.1,fun i => ?_,by unfold p; rw [z],?_⟩
  · rw [hist_calc hp.1 hq.1 ha.1 z (iter_succ _ hg) i]
  · unfold q; rw [tape_of_bits]
    exact (degree_eq _ _).mpr ⟨join_le hp.wit (TLe.refl _),join_r _ _⟩

theorem second_run (hs : Computes (bit x) s) (n : N M) :
    ∃ p q : Fn M, Inside p ∧ Inside q ∧
      (∀ i, q i = s (cp (cp i (history p q i)) (p i))) ∧
      lo (p 0) = n ∧ degree (join (witness p) (tape q)) = degree x := by
  let p := fun i => cp n (bit x i)
  have hp : Computes (bit x) p := (kon n).pair (Computes.self (bitIn x))
  let g := fun i h => cp h (cp (p i) (s (cp (cp i h) (p i))))
  have hg : Step g := fun i h =>
    let v := (FnV.fixed hp.1).call i
    h.cp (v.cp ((FnV.fixed hs.1).call ((i.cp h).cp v)))
  let a := iter 0 g
  have ha : Computes (bit x) a :=
    loop (s:=fun _ => g) ident (kon 0)
      (ident.right.right.pair ((hp.ap ident.right.left).pair
        (hs.ap ((ident.right.left.pair ident.right.right).pair (hp.ap ident.right.left)))))
  let q := fun i => s (cp (cp i (a i)) (p i))
  have hq : Computes (bit x) q := hs.ap ((ident.pair ha).pair hp)
  have z : a 0 = 0 := iter_zero _ hg
  refine ⟨p,q,hp.1,hq.1,fun i => ?_,lo_cp _ _,?_⟩
  · rw [hist_calc hp.1 hq.1 ha.1 z (iter_succ _ hg) i]
  · have eq : response p = bit x := funext fun i => hi_cp n (bit x i)
    rw [witness,eq,tape_of_bits]
    exact (degree_eq _ _).mpr ⟨join_le (TLe.refl _)
      (hq.bool.cong (fun i => (hq.1.bit_tape i).symm)),join_l _ _⟩

theorem uniform_position (ad : AD M) (B : M.obj) :
    (∃ i : N M, cones M fun d => M.mem (M.ordered i.v d) B) ∨
      cones M (fun d => ∀ i : N M, ¬ M.mem (M.ordered i.v d) B) := by
  obtain ⟨W,h,e⟩ := row_game M B
  rcases ad W h with ⟨s,hs,u⟩|⟨s,hs,u⟩
  · refine .inl ⟨lo (s (cp 0 0)),code s,fun x hx => ?_⟩
    obtain ⟨p,q,hp,hq,g,i,l⟩ := first_run (codeRead hs hx)
    have t := (e p q hp hq).mp ((u p q hp hq (by simpa only [ite_true] using g)).mpr trivial)
    unfold tested at t; rwa [i,l] at t
  · refine .inr ⟨code s,fun x hx i v => ?_⟩
    obtain ⟨p,q,hp,hq,g,m,l⟩ := second_run (codeRead hs hx) i
    apply (u p q hp hq (by simpa only [ite_false] using g)).mp
    apply (e p q hp hq).mpr
    unfold tested; rwa [m,l]

end IU881.Shift
