import IU863Decoder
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

namespace Vote
open Masking Prefix
variable {U a b r s : Real M} {n h k m : N M} {W : M.obj}

theorem triples {F : N M → Real M → Real M → Prop}
    (v : BiDef M F) : ∃ W, ∀ n a b, At W a b n ↔ F n a b := by
  let Y := M.power (M.power (M.power M.omega))
  let Z := M.sUnion (M.pair Y M.omega)
  let P := fun z => ∃ a r t, z = mark a r t ∧ F t a r
  have d : D (base M) P := by
    apply D.exR; apply D.exR; apply D.exN
    let a := (RV.view (V.last (base M))).up.up
    let r := (RV.view (V.last (base M).up)).up
    let t := Num.norm (V.last (base M).up.up)
    exact ((V.root M).up.up.up.eq ((a.v.ord r.v).ord t.v)).and (v t a r)
  obtain ⟨W,z⟩ := sep (M.power (M.power Z)) d
  refine ⟨W,fun t a r => ⟨fun u => ?_,fun v => ?_⟩⟩
  · obtain ⟨b,s,j,q,p⟩ := ((z _).mp u).2
    obtain ⟨w,y⟩ := op_inj (M:=M) q
    obtain ⟨e,f⟩ := op_inj (M:=M) w
    rwa [Real.ext e,Real.ext f,N.ext y]
  · refine (z _).mpr ⟨IU863.pair_bound (M:=M) ?_ ?_,a,r,t,rfl,v⟩
    · exact (M.union_spec _ _).mpr ⟨Y,(M.pair_spec _ _ _).mpr (.inl rfl),
        IU863.pair_bound (M:=M) ((M.power_spec _ _).mpr a.sub) ((M.power_spec _ _).mpr r.sub)⟩
    exact (M.union_spec _ _).mpr
      ⟨M.omega,(M.pair_spec _ _ _).mpr (.inr rfl),t.ok⟩

def Truncated (U : Real M) (k h : N M) (W : M.obj) :=
  ∀ n a b, At W a b (S n) → ¬stage U k n a ∧ ¬stage U k n b ∧
    Many h (fun j => At W (move j a) (move j b) n)

def Pass (U : Real M) (k h n : N M) (a b : Real M) :=
  ∃ W, Truncated U k h W ∧ At W a b n

theorem moveX (d : Num A i) (u : RV A x) :
    RV A (fun a => Masking.move (i a) (x a)) := Masking.moveD M d u

theorem truncD (U : Real M) (k h : N M) (d : V A f) :
    D A (fun x => Truncated U k h (f x)) := by
  unfold Truncated At mark Many OneOne ev
  repeat' first | with_reducible apply moveX | with_reducible apply stageD | jl1

theorem passD (U : Real M) (k h : N M) : BiDef M (Pass U k h) := by
  intro Γ A i x y d v u
  apply D.ex
  exact (truncD U k h (V.last _)).and
    (((v.v.up.ord u.v.up).ord d.v.up).mem (V.last _))

theorem pass_zero : Pass U k h 0 a b := by
  obtain ⟨W,d⟩ := triples (M:=M) (F:=fun n _ _ => n = 0)
    (fun v _ _ => v.eq (Num.const _))
  exact ⟨W,fun n _ _ e => (sn n ((d _ _ _).mp e)).elim,(d _ _ _).mpr rfl⟩

theorem pass_next :
    Pass U k h (S n) a b ↔ ¬stage U k n a ∧ ¬stage U k n b ∧
      Many h (fun j => Pass U k h n (move j a) (move j b)) := by
  have down (n a b) (v : Pass U k h (S n) a b) :
      ¬stage U k n a ∧ ¬stage U k n b ∧
        Many h (fun j => Pass U k h n (move j a) (move j b)) := by
    obtain ⟨W,r,t⟩ := v
    obtain ⟨g,j,m⟩ := r _ _ _ t
    exact ⟨g,j,m.map (fun _ _ u => ⟨W,r,u⟩)⟩
  refine ⟨down _ _ _,fun e => ?_⟩
  obtain ⟨W,d⟩ := triples (F:=fun i x y =>
    Pass U k h i x y ∨ i = S n ∧ x.v = a.v ∧ y.v = b.v)
    (fun v p q => (passD U k h v p q).or
      ((v.eq (Num.const _)).and ((p.v.eq (V.const _)).and (q.v.eq (V.const _)))))
  refine ⟨W,?_,(d _ _ _).mpr (.inr ⟨rfl,rfl,rfl⟩)⟩
  intro i x y t
  have w : ¬stage U k i x ∧ ¬stage U k i y ∧
      Many h (fun j => Pass U k h i (move j x) (move j y)) := by
    rcases (d _ _ _).mp t with t|⟨f,p,q⟩
    · exact down _ _ _ t
    rw [injS f,Real.ext p,Real.ext q]; exact e
  exact ⟨w.1,w.2.1,w.2.2.map (fun _ _ v => (d _ _ _).mpr (.inl v))⟩

theorem pass_prev (t : Pass U k h (S n) a b) : Pass U k h n a b := by
  obtain ⟨W,d⟩ := triples (F:=fun n => Pass U k h (S n))
    (fun v p q => passD U k h v.s p q)
  refine ⟨W,?_,(d _ _ _).mpr t⟩
  intro i x y w
  obtain ⟨p,q,f⟩ := pass_next.mp ((d _ _ _).mp w)
  exact ⟨fun v => p (stage_mono (.inr (next _)) _ v),
    fun v => q (stage_mono (.inr (next _)) _ v),f.map (fun _ _ e => (d _ _ _).mpr e)⟩

theorem pass_mono (l : n ≤ m) (t : Pass U k h m a b) : Pass U k h n a b := by
  apply D.ind (r:=fun j => n ≤ j → Pass U k h j a b → Pass U k h n a b)
    _ (fun v y => (anti v (zle _)).symm ▸ y) _ m l t
  · have d := passD U k h (Num.norm (V.root M)) (RV.const a) (RV.const b)
    exact ((Num.const _).le (Num.norm (V.root _))).imp
      (d.imp (passD U k h (Num.const _) (RV.const _) (RV.const _)))
  intro j ih v y
  rcases v with rfl|v
  · exact y
  exact ih (ltS.mp v) (pass_prev y)

end Vote

end IU863.Labels
end
