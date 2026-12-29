import RR.ModelReady
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

open Computes

/-- Internal relativized completeness. All the indices here range over N M.
A single first-halting time issues one prediction. The prediction at a
late first-halting time would contradict the avoided test level. -/
theorem relative_complete (a : TLe x y) (h : Codes x y e) (v : TLe r y)
    (ml : MartinLof x r) : degree y = degree (jump x) := by
  obtain ⟨c,u⟩ := Finite.compile v
  obtain ⟨f,d,w⟩ := ready a h v u
  obtain ⟨j,g⟩ := prediction (guessPC x e c) ml
  have z (k : N M) (l : j ≤ k) : Found x k (f k) ↔ Halts x k := by
    constructor
    · rintro ⟨t,_,m⟩
      exact ⟨t,m⟩
    intro b
    obtain ⟨s,p⟩ := fresh b
    exact ⟨s,(split_lt _ _).resolve_right
      (fun q => g k s l p (ready_predicts h u (w k) q)),p.1⟩
  apply (degree_eq _ _).mpr
  refine ⟨domain_upper (e:=e) h,?_⟩
  apply read_tape
  let b := tab j (bit (jump x))
  have t : Check (bit y) (fun k => Found x k (f k)) := by
    have s : Check (bit x) (fun i => Found x (lo i) (hi i)) :=
      foundPC ident.left ident.right
    simpa only [lo_cp,hi_cp] using
      (show Check (bit y) (fun i => Found x (lo i) (hi i)) from
        Computes.trans a s).pre (ident.pair d)
  apply (Finite.selectPC (Check.lt ident (kon j))
    (Check.eq ((kon b).look ident) (kon 1)) t).congr
  intro i
  by_cases l : i < j
  · simp only [l,ite_true,b,look_tab (bitIn _) l]
  simp only [l,ite_false,z _ ((total j i).resolve_right l),jump_spec]

theorem onCone_inter {P Q : Real M → Prop} (a : OnCone P) (b : OnCone Q) :
    OnCone (fun x => P x ∧ Q x) := by
  obtain ⟨r,p⟩ := a
  obtain ⟨s,q⟩ := b
  exact ⟨join r s,fun x l => ⟨p x ((join_l r s).trans l),q x ((join_r r s).trans l)⟩⟩

theorem jump_on_cone {F : Real M → M.obj} (a : OnCone (Raises F))
    (b : OnCone (RandomBelow F)) (d : OnCone (DegreeCE F)) :
    OnCone (fun x => F x = degree (jump x)) := by
  obtain ⟨s,l⟩ := onCone_inter a (onCone_inter b d)
  refine ⟨s,fun x m => ?_⟩
  obtain ⟨⟨t,h,u,_⟩,⟨v,r,p,w,g⟩,y,q,e,z⟩ := l x m
  have i : TLe t y := ((degree_eq _ _).mp (h.symm.trans q)).1
  have j : TLe v y := ((degree_eq _ _).mp (p.symm.trans q)).1
  exact q.trans (relative_complete (u.trans i) (e:=e) z (w.trans j) g)

end RR.Internal
