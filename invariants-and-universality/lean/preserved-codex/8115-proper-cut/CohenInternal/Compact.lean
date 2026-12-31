import CohenInternal.Incidence
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenInternal
open LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {P : N M → N M → Real M → Prop} {e : N M}
variable {X Y Z : Γ → Real M} {I J K₀ H L Q T : Γ → N M} {p : N M}

theorem stageVarD (u : Stages y P) (i : Num C I) (t : Num C T) (x : RV C X) :
    D C (fun z => P (I z) (T z) (X z)) := by
  obtain ⟨U,_,_,g⟩ := u.realize
  exact (stageD (RV.const U) i t x).congr fun _ => g _ _ _

theorem batch_bound {F : N M → N M → Prop} (d : SeqDef M F)
    (g : ∀ i t h, t ≤ h → F i t → F i h) (a : ∀ i, ∃ t, F i t) (n : N M) :
    ∃ h, ∀ i, i < n → F i h := by
  apply D.ind (r:=fun n => ∃ h, ∀ i, i < n → F i h) _ _ _ n
  · apply D.exN;apply D.allN
    let i := Num.norm (IU823FO.V.last (base M).up)
    exact (i.lt (Num.norm (IU823FO.V.root M)).up.up).imp
      (d i (Num.norm (IU823FO.V.last (base M))).up)
  · exact ⟨0,fun i h => (lt0 i h).elim⟩
  intro j ih
  obtain ⟨h,b⟩ := ih
  obtain ⟨t,c⟩ := a j
  refine ⟨plus h t,?_⟩
  intro i e
  rcases ltS.mp e with rfl | e
  · exact g _ _ _ (leQ _ _) c
  exact g _ _ _ (leP _ _) (b _ e)

def PairD (M : Model.{u}) (F : N M → Real M → Real M → Prop) :=
  ∀ {Γ : Type u} {C : Ctx M Γ} {T : Γ → N M} {X Y : Γ → Real M},
    Num C T → RV C X → RV C Y → D C (fun i => F (T i) (X i) (Y i))

theorem pair_stage {F : N M → Real M → Real M → Prop} (d : PairD M F)
    (l : ∀ t x y r s, Agree x r t → Agree y s t → F t x y → F t r s)
    (g : ∀ t h, t ≤ h → ∀ x y, F t x y → F h x y)
    (a : ∀ x y, ∃ t, F t x y) : ∃ t, ∀ x y, F t x y := by
  let H (t : N M) (x : Real M) := ∀ y, F t x y
  have u : ChoiceDef M H := by
    intro Γ A I X i x
    apply D.allR
    exact d i.up x.up (RV.view (IU823FO.V.last A))
  apply bounded_stage u (fun t x r b v y => l t _ _ _ _ b (same y t) (v y))
    (fun t h b x v y => g t h b x y (v y))
  intro x
  apply bounded_stage (P:=fun t y => F t x y)
  · exact fun i y => d i (RV.const x) y
  · exact fun t y s b v => l t _ _ _ _ (same x t) b v
  · exact fun t h b y => g t h b x y
  exact a x

def closedRow (P : N M → N M → Real M → Prop) (i : N M) (z : Real M) :=
  ∀ h, ¬ P i h z

def compatible (e : N M) (V : Real M) (A : Real M → N M → Prop)
    (P : N M → N M → Real M → Prop) :=
  ∀ i z, closedRow P i z → ∃ B, Runs e (join V z) B ∧ A B (lo i)

def clash (e : N M) (V : Real M) (t : N M) (x y : Real M) :=
  ∃ k B C, trial e V B k t x ∧ trial e V C k t y ∧ k ≤ t ∧ ¬ Agree B C k

theorem clashD (e : N M) (V : Real M) (t : Num C T) (x : RV C X) (y : RV C Y) :
    D C (fun i => clash e V (T i) (X i) (Y i)) := by
  apply D.exN;apply D.exR;apply D.exR
  let k := (Num.norm (IU823FO.V.last C)).up.up
  let b := (RV.view (IU823FO.V.last C.up)).up
  let c := RV.view (IU823FO.V.last C.up.up)
  exact (LeastPredecessor.Internal.trialD (Num.const _) (RV.const _) b k t.up.up.up x.up.up.up).and
    ((LeastPredecessor.Internal.trialD (Num.const _) (RV.const _) c k t.up.up.up y.up.up.up).and
      ((k.le t.up.up.up).and (agreeD b c k).neg))

theorem clash.grow (a : clash e V t x y) (l : t ≤ h) : clash e V h x y := by
  obtain ⟨k,B,C,b,c,f,r⟩ := a
  exact ⟨k,B,C,writes.grow b l,writes.grow c l,ll f l,r⟩

theorem clash.move (a : clash e V t x y) (b : Agree x r t) (c : Agree y s t) : clash e V t r s := by
  obtain ⟨k,B,C,p,q,f,z⟩ := a
  exact ⟨k,B,C,trialL _ _ _ _ _ _ _ b p,trialL _ _ _ _ _ _ _ c q,f,z⟩

theorem clash.exists (a : Runs e (join V x) B) (g : Runs e (join V y) G) (u : B ≠ G) :
    ∃ t, clash e V t x y := by
  apply Classical.byContradiction
  intro hn
  apply u
  apply ext_one
  intro i
  obtain ⟨t,b⟩ := Runs.prefix a (S i)
  obtain ⟨h,c⟩ := Runs.prefix g (S i)
  have r : Agree B G (S i) := not_not.mp fun z =>
    hn ⟨plus (plus t h) (S i),S i,B,G,b.grow (ll (leP _ _) (leP _ _)),
      c.grow (ll (leQ _ _) (leP _ _)),leQ _ _,z⟩
  rw [r i (next _)]

end CohenInternal
