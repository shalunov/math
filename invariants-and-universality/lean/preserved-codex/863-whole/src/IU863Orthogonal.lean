import IU863FlipBit
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 4400

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels.Walsh
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {f g : Γ → M.obj}
variable {n m l : N M}
open Masking Vote


def Different (m : N M) (s t : Real M) (v w : Fn M) :=
  ∃ k, (member m s v k ∧ ¬member m t w k) ∨ (member m t w k ∧ ¬member m s v k)
structure Wires (m l : N M) (v : Fn M) (T : Real M → Real M) : Prop where
  tapeD : MapR M T
  internal : Inside v
  inj : ∀ i j, v i = v j → i = j
  reads : ∀ a i, bit (T a) i = bit a (v i)
  local_map : ∀ a b, Agree a b l → Agree (T a) (T b) m

variable {s t a b : Real M} {v w : Fn M} {T U : Real M → Real M}
theorem Wires.sign (d : Wires m l v T) (s a : Real M) (k : N M) :
    chi m s (T (toggleBit k a)) =
      if member m s v k then -chi m s (T a) else chi m s (T a) := by
  apply change_sign d.internal d.inj
  intro i; rw [d.reads,d.reads,toggled]

theorem Wires.zr (d : Wires m l v T) (s : Real M) :
    ZR (fun a => chi m s (T a)) := fun _ _ _ x => chiR _ _ (d.tapeD x)

theorem orthogonal (x : Wires m l v T) (y : Wires m l w U) (d : Different m s t v w) :
    mass l (fun a => chi m s (T a) * chi m t (U a)) = 0 := by
  obtain ⟨k,p⟩ := d
  apply cancelPair ((x.zr s).mul (y.zr t)) _ k
  · intro a; rw [x.sign,y.sign]
    rcases p with p|p
    · rw [ite_eq_left p.1,ite_eq_right p.2]; grind
    rw [ite_eq_left p.1,ite_eq_right p.2]; grind
  intro a b h; dsimp only
  rw [chi_flat _ _ _ _ (x.local_map _ _ h),chi_flat _ _ _ _ (y.local_map _ _ h)]

theorem different_same (e : ∀ i j, v i = v j → i = j) (d : ¬Agree s t m) :
    Different m s t v v := by
  obtain ⟨i,g⟩ := not_forall.mp d
  obtain ⟨l,z⟩ := not_imp.mp g
  have f (x : Real M) : member m x v (v i) ↔ bit x i = 1 := by
    refine ⟨?_,fun u => ⟨_,l,u,rfl⟩⟩
    rintro ⟨j,_,u,h⟩; rwa [← e j i h]
  refine ⟨v i,?_⟩
  rw [f,f]
  rcases IU863.Readout.bit_cases s i with u|u <;>
    rcases IU863.Readout.bit_cases t i with r|r <;> grind

theorem orth_same (x : Wires m l v T) (s t : Real M) :
    mass l (fun a => chi m s (T a) * chi m t (T a)) =
      oneAt (Agree s t m) (volume l) := by
  by_cases e : Agree s t m
  · rw [one_yes e,massEq _ (G:=fun _ => 1) (by
      intro a; rw [chi_comm _ s,chi_flat _ _ _ _ e,chi_comm,chi_sq]),massC]
    grind
  rw [one_no e]
  exact orthogonal x x (different_same x.inj e)

theorem idWire (m : N M) : Wires m m id id :=
  ⟨fun _ _ _ x => x,(Computes.ident (o:=id)).1,fun _ _ e => e,fun _ _ => rfl,fun _ _ e => e⟩

theorem rollD (p : Num A i) (d : RV A x) :
    RV A (fun a => roll (i a) (x a)) := by
  apply FnV.tape (t:=fun a p => bit (x a) (Masking.up (i a) p))
  let v := Num.norm (V.last A)
  apply bitD d.up
  apply Num.cp (((FnV.fixed (inc_comp (o:=id) Computes.ident).1).call v.lo))
  unfold Masking.flip top pushCol tailCol; fd

theorem up_inj (j : N M) : ∀ i k, Masking.up j i = Masking.up j k → i = k := by
  have e (i : N M) : down j (Masking.up j i) = i := by
    rw [down,Masking.up,lo_cp,hi_cp,dec_inc,flip_twice,coords]
  intro i k t
  exact (e i).symm.trans ((congrArg (down j) t).trans (e k))

theorem rollWire {h n A D j : N M} (d : Rule h n (ev m) l A D)
    (g : j < ev h) : Wires m l (Masking.up j) (roll j) := by
  have u : Inside (Masking.up j) := (show Computes (id : Fn M) _ from
    (inc_comp Computes.ident.left).pair (flip_comp (.kon j) Computes.ident.right)).1
  refine ⟨fun _ _ _ x => rollD (Num.const _) x,u,up_inj j,(fun a i => roll_bit a j i),?_⟩
  intro a b e
  have p := d.2.1 j g (join a a) (join b b) ((join_agree e e).mono (leP _ _))
  have t := (split_agree p).1
  rwa [move,move,left_join,left_join,left_join,left_join] at t
end IU863.Labels.Walsh
end
