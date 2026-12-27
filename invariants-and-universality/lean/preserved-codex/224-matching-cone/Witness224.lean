import Compile224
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
variable {F P : M.obj} {l k : N M}

theorem large_real (a : Large W k) : ∃ x, ¬OpenAt W 0 x := by
  have h (n) : ∃ x, ¬stage W 0 n x := by
    apply byContradiction
    intro bad
    have e : Card (slice (fun x => ¬stage W 0 n x) n) 0 :=
      Card.zero fun _ ⟨x,_,w⟩ => bad ⟨x,w⟩
    have u := closed_gt a n
    rw [size,e.value,zero_stretch] at u
    exact lt0 _ u
  obtain ⟨x,t⟩ := nested (closedD W).1 (closedD W).2.1 (closedD W).2.2 h
  exact ⟨x,fun e => let ⟨n,v⟩ := (covered _ _ _).mp e; t n v⟩

theorem simulate (a : Large W k)
    (ev : ∀ r, ¬ OpenAt W 0 r → Evaluated (join y r) x i) :
    ∃ g, Computes (bit y) g ∧ ∀ r, ¬OpenAt W 0 r → Sim r g (bit x) := by
  obtain ⟨z,hz⟩ := large_real a
  obtain ⟨n,l,P,F,d,v,_,u,_⟩ := ev z hz
  obtain ⟨g,c,s⟩ := compile_all u v
  refine ⟨g,c,fun r hr => ?_⟩
  obtain ⟨m,j,Q,G,d',_,_,e,f⟩ := ev r hr
  obtain ⟨rfl,h⟩ := cp_inj (d.symm.trans d')
  obtain ⟨rfl,h₁⟩ := cp_inj h
  have w := (history_exact (fnVal M P) (fnVal M P) (fnVal M Q) (fnVal M Q) n).mp h₁
  rw [f]
  exact s r G fun t ht => by rw [(w t ht).1]; exact e t ht

theorem uniform_stable {P : N M → Prop} (d : LocalPred M P)
    (u : ∀ x, ¬OpenAt W 0 x → Stable x P) :
    ∃ n, ∀ x, ¬stage W 0 n x → ∀ w, n ≤ lo w → Agree x (unword w) n → P w := by
  let C := fun n x => ¬stage W 0 n x ∧
    ∃ w, n ≤ lo w ∧ Agree x (unword w) n ∧ ¬P w
  have dc : ChoiceDef M C := by
    intro Γ A i y a b
    apply D.and ((closedD W).1 a b)
    apply D.exN
    let v := Num.norm (V.last A)
    exact (a.up.le v.lo).and ((agreeD b.up (unwordD v) a.up).and (d v).neg)
  have anti : AntitoneR C := by
    rintro i j l x ⟨h,w,p,q,f⟩
    exact ⟨(closedD W).2.1 i j l x h,w,ll l p,q.mono l,f⟩
  have loc (i) : Local i (C i) := by
    rintro x y a ⟨h,w,p,q,f⟩
    exact ⟨(closedD W).2.2 i x y a h,w,p,fun j l => (a _ l).symm.trans (q _ l),f⟩
  apply byContradiction
  intro bad
  have live (n) : ∃ x, C n x := by
    apply byContradiction
    intro t
    exact bad ⟨n,fun x hx w l e => byContradiction fun b => t ⟨x,hx,w,l,e,b⟩⟩
  obtain ⟨x,t⟩ := nested dc anti loc live
  obtain ⟨n,h⟩ := u x fun b => let ⟨n,v⟩ := (covered _ _ _).mp b; (t n).1 v
  obtain ⟨w,l,e,v⟩ := (t n).2
  exact v (h w l e)

end Joined224
