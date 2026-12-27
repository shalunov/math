import ChartRead874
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
include z

theorem sm_two : IU.SmallTests.Binary B.two :=
  ⟨B.empty,B.one,B.empty_spec,(z.succ_mem · _),(z.succ_mem · _)⟩

theorem read_word (u : IU.SmallTests.Word s B.omega) (d : IU.SmallTests.Graph s T) :
    B.Map s T B.two := by
  obtain ⟨b,m,h,_,p⟩ := u
  obtain rfl := IU.SmallTests.Graph.dom_eq (sm_zf z) p.1 d
  have e := (sm_zf z).ext (a:=b) (b:=B.two) fun x =>
    (IU892Transfer.binary_cases (sm_zf z) (sm_omega z) h x).trans
      (IU892Transfer.binary_cases (sm_zf z) (sm_omega z) (sm_two z) x).symm
  subst b
  exact (sm_map z).mp p

theorem code_agree (p : B.Map s n.v B.two) (a : B.Map r B.omega B.two)
    (b : B.Map x B.omega B.two) (u : B.sub s r) :
    IU822Internal.DiagProb.agrees x r n.v ↔ B.sub s x := by
  constructor
  · intro g t h
    obtain ⟨i,m,rfl⟩ := p.1 _ h
    exact app_iff.mp ((g _ m _).mpr (app_iff.mpr (u _ h)))
  · intro h i m y
    change B.mem i n.v at m
    have a' := z.app_eq a (u _ (p.2 _ m).2)
    have b' := z.app_eq b (h _ (p.2 _ m).2)
    rw [app_iff,app_iff]
    constructor
    · intro k
      rw [← z.app_eq b k,b']
      exact u _ (p.2 _ m).2
    · intro k
      rw [← z.app_eq a k,a']
      exact h _ (p.2 _ m).2

theorem word_cyl (hc : maps B.toSets B.omega B.two C) (p : B.Map s n.v B.two)
    (a : B.Map r B.omega B.two) (u : B.sub s r) :
    IU822Internal.DiagProb.cylinder v r n.v ↔ IU.SmallTests.Cylinder v s C := by
  apply forall_congr'
  intro x
  have k : IU822Internal.binary x ∧ IU822Internal.DiagProb.agrees x r n.v ↔
      B.mem x C ∧ B.sub s x := by
    rw [codes_binary z hc]
    exact and_congr_right (fun m => code_agree z p a ((hc _).mp m) u)
  exact iff_congr Iff.rfl k

theorem native_word_mass (hc : maps B.toSets B.omega B.two C)
    (f : NativeFair B μ) (p : B.Map s n.v B.two) (t : IU.SmallTests.Cylinder v s C) :
    ∃ b, IU.SmallTests.Get (coinGraph B μ) v b ∧
      rationalValue b (1 : N B).v (IU821FO.pow n).v := by
  obtain ⟨r,m,a⟩ := IU.SmallTests.BM.pad (sm_zf z) ((sm_map z).mpr p)
    (z.omega_trans _ n.ok) (show B.mem B.empty B.two from (z.succ_mem _ _).mpr (.inl z.one_mem))
  have r' := (sm_map z).mp m
  obtain ⟨u,b,o,j,k,g,e,z',w,h,l⟩ := f.2.2 r n.v
    ((codes_binary z hc).mpr ((hc _).mpr r')) (nat_iff.mpr n.ok)
  have eq : u = v := B.ext _ _ (fun x => ((word_cyl z hc p r' a).mp g x).trans (t x).symm)
  subst u
  obtain rfl := zero_iff.mp z'
  obtain rfl := succ_iff.mp w
  rw [dyadic_power n h] at l
  exact ⟨b,sm_app.mp e,l⟩

#print axioms code_agree
#print axioms word_cyl
#print axioms native_word_mass
end IU874.Link
