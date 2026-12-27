import ChartCuts874
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open IU16410 IU823FO Classical
noncomputable section
universe u
namespace IU874.Link
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ}
variable {p q : Fn B} {n : N B}
open IU862.Native.Arithmetic IU862.Native.Iteration IU882
variable {k i j m : N B}

variable {I X Y U T R C Z F W H L e x y g : B.obj}
variable (z : ZF B.toSets)

variable {E D P K O a μ : B.obj}
open IU862.Native.Bridge IU822Internal.DiagProb
open IU.SmallTests.DMeasure
variable {s v r : B.obj}


open IU892Transfer (native)
local notation "RZ" => native (sm_zf z) (sm_omega z)
open IU862.Native.Iteration.Raw
include z

theorem sm_add (g : sumCut x y v) : IU.SmallTests.AddCuts v x y B.omega := by
  intro i j h
  have p := code_rat.mpr h
  rw [← sm_app,g i j p]
  constructor
  · rintro ⟨a,b,d,t,f,k,r,s,l,u⟩
    let a' : N B := ⟨a,nat_iff.mp f.1⟩
    let b' : N B := ⟨b,nat_iff.mp k.1⟩
    have e := (add_iff a' b').mp l
    subst t
    have j : fraction (plus a' b').v d := ⟨nat_iff.mpr (plus a' b').ok,f.2⟩
    exact ⟨d,a,b,_,code_rat.mp f,nat_iff.mp k.1,(plus a' b').ok,
      r.imp (fun m => m) sm_app.mp,s.imp (fun m => m) sm_app.mp,
      (code_sum z a' b' (plus a' b')).mp l,(ratio_any z p j).mp u⟩
  · rintro ⟨d,a,b,t,f,k,l,r,s,g,u⟩
    have a' := code_rat.mpr f
    have b' : fraction b d := ⟨nat_iff.mpr k,a'.2⟩
    have t' : fraction t d := ⟨nat_iff.mpr l,a'.2⟩
    exact ⟨_,_,_,_,a',b',r.imp (fun m => m) sm_app.mpr,s.imp (fun m => m) sm_app.mpr,
      (code_sum z ⟨a,f.1⟩ ⟨b,k⟩ ⟨t,l⟩).mpr g,(ratio_any z p t').mpr u⟩

omit z in
theorem read_coin (h : IU.SmallTests.Get (coinGraph B μ) x y) :
    B.mem x (translatedFamily B) ∧ y = liftCut B (read B μ (pull B x)) := by
  have a := ((app_read (lawLift_maps (translatedFamily B) μ)).mp (sm_app.mpr h)).1
  exact ⟨a,(lawLift_app μ a _).mp (sm_app.mpr h)⟩

theorem sm_coin_add (f : NativeFair B μ) (a : IU.SmallTests.Get (coinGraph B μ) x U)
    (b : IU.SmallTests.Get (coinGraph B μ) y T) (s : IU.SmallTests.DisjointIn x y)
    (t : IU.SmallTests.JoinSet v x y) (c : IU.SmallTests.Get (coinGraph B μ) v W) :
    IU.SmallTests.AddCuts W U T B.omega := by
  obtain ⟨p,rfl⟩ := read_coin a
  obtain ⟨q,rfl⟩ := read_coin b
  obtain ⟨_,rfl⟩ := read_coin c
  have j : pull B v = TapeUnion B (pull B x) (pull B y) := by
    apply B.ext
    intro u
    rw [pull_spec,tapeUnion_spec,pull_spec,pull_spec]
    exact (and_congr Iff.rfl (t _)).trans and_or_left
  have d (u) : ¬ (B.mem u (pull B x) ∧ B.mem u (pull B y)) :=
    fun h => s _ ((pull_spec _ _).mp h.1).2 ((pull_spec _ _).mp h.2).2
  have e := ((translated_spec _).mp p).2
  have w := ((translated_spec _).mp q).2
  rw [j,probability_add_two f.1 e w d]
  exact sm_add z (liftCut_sum (f.1.1.2 _ e) (f.1.1.2 _ w))

#print axioms sm_add
#print axioms read_coin
#print axioms sm_coin_add
end IU874.Link
