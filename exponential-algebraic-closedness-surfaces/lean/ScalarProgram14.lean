module
public import TowerCut14
@[expose] public section
noncomputable section
open Set Function Polynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff

inductive Instr (β : Type)
  | num (a : ℤ)
  | ring (o : RingOp) (i j : β)
  | unary (e : Bool) (i : β)
  | inv (i : β)
  | flag (i j : β)

def Instr.eval {β} : Instr β→(β→ℝ)→ℝ
  | .num a,_=>a
  | .ring o i j,v=>o.apply (v i) (v j)
  | .unary e i,v=>value e (v i)
  | .inv i,v=>(v i)⁻¹
  | .flag i j,v=>if v i<v j then 1 else 0

inductive Program : Type→Type 1
  | read {β} (j : β) : Program β
  | step {β} (s : Instr β) (p : Program (Option β)) : Program β

namespace Program
variable {β S A : Type} [CommRing A]
def run : {β:Type}→Program β→(β→ℝ)→ℝ
  | _,.read j,v=>v j
  | _,.step s p,v=>p.run (Option.elim' (s.eval v) v)

def cut (p : Program β) (T : OpenTower S A) (v : β→A) : S→ℝ→Prop :=
  fun x t=>p.run (fun j=>T.ev x t (v j))=0

theorem env_eq {a b : ℝ} {v w : β→ℝ} (h:a=b) (hv : ∀j,v j=w j) :
    Option.elim' a v=Option.elim' b w := by rw [h,funext hv]

theorem again (p : Program (Option β)) {A B S U : Type} [CommRing A] [CommRing B]
    (T:OpenTower S A) (V:OpenTower U B) (s:Instr β) (ρ:U→S) (v:β→A) (w:β→B) (y:B)
    (old : ∀x t,t∈V.dom x→∀j,V.ev x t (w j)=T.ev (ρ x) t (v j))
    (newv : ∀x t,t∈V.dom x→V.ev x t y=s.eval (fun j=>T.ev (ρ x) t (v j)))
    (h : ThinOn V.dom (p.cut V (Option.elim' y w))) :
    ThinOn V.dom (fun x t=>(step s p).cut T v (ρ x) t) := by
  apply thin_congr _ h
  intro x t ht
  have eq : (fun j=>V.ev x t (Option.elim' y w j))=
      Option.elim' (s.eval (fun j=>T.ev (ρ x) t (v j))) (fun j=>T.ev (ρ x) t (v j)) := by
    funext j;cases j with
    | none=>exact newv x t ht
    | some j=>exact old x t ht j
  change p.run _=0 ↔ p.run _=0
  rw [eq]

theorem choose_two {I : S→Set ℝ} {p q r : S→ℝ→Prop}
    (hp:ThinOn I p) (hq:ThinOn I q)
    (choose : ∀x,(∀t∈I x,r x t↔p x t) ∨ (∀t∈I x,r x t↔q x t)) : ThinOn I r := by
  obtain ⟨A,hA⟩ := hp
  obtain ⟨B,hB⟩ := hq
  refine ⟨A+B,fun x he=>?_⟩
  rcases choose x with h|h
  · have e (t) : (t∈I x ∧ r x t)↔(t∈I x ∧ p x t) := and_congr_right (h t)
    simp only [e] at he ⊢;exact (hA x he).mono (by omega)
  have e (t) : (t∈I x ∧ r x t)↔(t∈I x ∧ q x t) := and_congr_right (h t)
  simp only [e] at he ⊢;exact (hB x he).mono (by omega)

theorem free_sign (T:OpenTower S A) (h:A) (x:T.FreeParam h) :
    (∀t∈x.I,0<T.v h x.x t) ∨ (∀t∈x.I,¬0<T.v h x.x t) := by
  by_cases pos : ∃u∈x.I,0<T.v h x.x u
  · obtain ⟨u,hu,up⟩:=pos
    left;intro t ht
    by_contra hn
    have H := x.cv.isPreconnected.intermediate_value ht hu ((T.analytic h x.x).continuousOn.mono x.sub)
    obtain ⟨v,hv,z⟩:=H (show (0:ℝ)∈Icc (T.v h x.x t) (T.v h x.x u) from ⟨le_of_not_gt hn,up.le⟩)
    exact x.nz v hv z
  right;exact fun t ht hn=>pos ⟨t,ht,hn⟩

theorem uniform (p : Program β) (T : OpenTower S A) (v : β→A) : ThinOn T.dom (p.cut T v) := by
  induction p generalizing A S with
  | read j =>
    obtain ⟨K,hK⟩:=T.uniform (v j)
    refine ⟨K,fun x he=>?_⟩
    by_cases nz : ∃t∈T.dom x,T.ev x t (v j)≠0
    · exact hK x nz
    push Not at nz
    have eq : {t|t∈T.dom x ∧ (read j).cut T v x t}=T.dom x := by
      ext t;exact and_iff_left_of_imp fun ht=>nz t ht
    rw [eq,(T.isOpen x).interior_eq] at he
    intro s hs
    have empty : s=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun t ht=>by have mem: t∈T.dom x := (hs t ht).1;rw [he] at mem;exact mem
    simp [empty]
  | step s p ih =>
    cases s with
    | num a =>
      apply again p T T (.num a) id v v (a:A) (fun _ _ _ _=>rfl) _ (ih T _)
      intro x t _;simp [Instr.eval]
    | ring o i j =>
      apply again p T T (.ring o i j) id v v (o.apply (v i) (v j)) (fun _ _ _ _=>rfl) _ (ih T _)
      intro x t _;cases o <;> simp [Instr.eval,RingOp.apply]
    | unary e i =>
      let V:=T.extend e (v i)
      apply again p T V (.unary e i) id v (Polynomial.C∘v) X _ _ (ih V _)
      · intro x t ht j;simp [V,OpenTower.extend,OpenTower.extendEv]
      intro x t ht;simp [V,OpenTower.extend,OpenTower.extendEv,OpenTower.Y,OpenTower.v,Instr.eval]
    | inv i =>
      apply T.split_cut (v i)
      · let V:=T.zeroTower (v i)
        apply again p T V (.inv i) Subtype.val v v 0 (fun _ _ _ _=>rfl) _ (ih V _)
        intro x t ht; have hz : T.ev x.val t (v i)=0 := x.property t ht
        simp [Instr.eval,hz]
      let U:=T.freeTower (v i)
      have good : ∀x t,t∈U.dom x→U.v (v i) x t≠0 := fun x t ht=>x.nz t ht
      let V:=U.invert (v i) good
      apply again p T V (.inv i) OpenTower.FreeParam.x v (Polynomial.C∘v) X _ _ (ih V _)
      · intro x t ht j;simp [V,U,OpenTower.invert,OpenTower.invEv,OpenTower.freeTower,OpenTower.restrict]
      intro x t ht;simp [V,U,OpenTower.invert,OpenTower.invEv,OpenTower.freeTower,OpenTower.restrict,OpenTower.v,Instr.eval]
    | flag i j =>
      let h:=v j-v i
      apply T.split_cut h
      · let V:=T.zeroTower h
        apply again p T V (.flag i j) Subtype.val v v 0 (fun _ _ _ _=>rfl) _ (ih V _)
        intro x t ht
        have z:=x.property t ht
        change T.ev x.val t (v j-v i)=0 at z
        rw [map_sub,sub_eq_zero] at z
        simp [Instr.eval,z]
      let V:=T.freeTower h
      apply choose_two (ih V (Option.elim' 1 v)) (ih V (Option.elim' 0 v))
      intro x
      have aux (a : A) (t:ℝ) (eq:V.ev x t a=Instr.eval (.flag i j) (fun k=>T.ev x.x t (v k))) :
          (step (.flag i j) p).cut T v x.x t ↔ p.cut V (Option.elim' a v) x t := by
        have E : (fun k=>V.ev x t (Option.elim' a v k)) =
            Option.elim' (Instr.eval (.flag i j) (fun k=>T.ev x.x t (v k))) (fun k=>T.ev x.x t (v k)) := by
          funext k;cases k <;> first | exact eq | rfl
        change p.run _=0 ↔ p.run _=0;rw [E]
      rcases free_sign T h x with pos|np
      · left;intro t ht;apply aux 1 t
        have z:=pos t ht
        change 0<T.ev x.x t (v j-v i) at z;rw [map_sub,sub_pos] at z
        simp [Instr.eval,z]
      right;intro t ht;apply aux 0 t
      have z:=np t ht
      change ¬0<T.ev x.x t (v j-v i) at z;rw [map_sub,sub_pos] at z
      simp [Instr.eval,z]
end Program
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
end
